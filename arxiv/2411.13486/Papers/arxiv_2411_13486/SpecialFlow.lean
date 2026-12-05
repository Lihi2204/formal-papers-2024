module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals",
arXiv:2411.13486 (v1), https://arxiv.org/abs/2411.13486.
Original paper copyright (c) 2024 Valery V. Ryzhikov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import PaperLib.Dynamics.Flow.SuspensionMeasure.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Dynamics.Ergodic.Ergodic

import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Two-Sided Special Flows and Planar Euclidean Phase Spaces

This module constructs two-sided $\mathbb{R}$-special flows over an invertible base
transformation $P : A \simeq A$ and a positive integrable roof function $r : A \to \mathbb{R}$
without imposing any uniform positive lower bound on $r$, together with the $L^2$ / planar
Euclidean phase space carrier `SpecialPhaseL2` used in Section 2 of
Ryzhikov
(`arXiv:2411.13486v1`).

1. **Two-sided $\mathbb{Z}$-Birkhoff sums and the non-exploding base locus**:
   - `zBirkhoffSum`: two-sided $\mathbb{Z}$-cocycle extending
     `birkhoffSum` along
     forward and backward orbits of $P : A \simeq A$, satisfying the exact additive cocycle
     identity `zBirkhoffSum_add` and strict monotonicity along
     positive-roof orbits.
   - `nonExplodingBaseSet`: the $P$-invariant measurable locus of base
     points $a \in A$
     with strictly positive roof along the $\mathbb{Z}$-orbit and divergent forward and backward
     Birkhoff sums, proved to have full measure on any finite measure space via Poincaré
     recurrence (`ae_mem_nonExplodingBaseSet`).

2. **Two-sided lap counter and exact $\mathbb{R}$-flow group action**:
   - `zLapCount`: integer lap counter selecting the unique bracket
     $[S_m r(a), S_{m + 1} r(a))$ containing $u \in \mathbb{R}$ when
     $a \in \mathrm{nonExplodingBaseSet}\;P\;r$.
   - `specialFlow`: two-sided special flow $\Phi_r^t : A \times \mathbb{R}
     \to A \times
     \mathbb{R}$ satisfying exact $\mathbb{R}$-group identities
     (`specialFlow_zero`,
     `specialFlow_add`), phase-space invariance, agreement with
     `Dynamics.specialSemiflow` for $t \ge 0$, local vertical translation, and joint Borel
     measurability.

3. **Measure preservation, ergodicity, and the planar Euclidean phase space**:
   - `measurePreserving_specialFlow_restrict`,
     `measurePreserving_specialFlow_suspensionMeasure`,
     `isErgodicSemiflow_specialFlow_restrict`, and
     `isErgodicSemiflow_specialFlow_suspensionMeasure`: invariance and
     ergodicity of
     `specialFlow` without uniform lower bounds on the roof $r$.
   - `specialPhaseSetL2`, `SpecialPhaseL2`,
     `specialFlowL2`,
     `specialPhaseL2MeasurableEquiv`, and
     `specialPhaseL2Measure`: the
     `WithLp 2 (A × ℝ)` phase space subtype, its normalized suspension measure, finite-measure
     and probability-measure properties, joint measurability, measure preservation, ergodicity,
     and local Euclidean distance preservation
     (`dist_specialFlowL2_eq_abs_sub`,
     `exists_pos_forall_dist_specialFlowL2_eq`).

## Main declarations

- `zBirkhoffSum`, `zBirkhoffSum_add`,
  `strictMono_zBirkhoffSum`
- `nonExplodingBaseSet`,
  `mem_nonExplodingBaseSet_zpow_iff`,
  `measurableSet_nonExplodingBaseSet`,
  `ae_mem_nonExplodingBaseSet`
- `existsUnique_zBirkhoffSum_bounds`,
  `zLapCount`, `zLapCount_spec`,
  `zLapCount_eq_iff`, `measurable_zLapCount`
- `specialFlow`, `specialFlow_zero`,
  `specialFlow_add`,
  `specialFlow_mem_specialPhaseSpace_iff`,
  `specialFlow_eq_specialSemiflow_of_nonneg`,
  `specialFlow_eq_add_of_mem_Ico`,
  `measurable_specialFlow_uncurry`,
  `measurable_specialFlow`
- `measurePreserving_specialFlow_restrict`,
  `measurePreserving_specialFlow_suspensionMeasure`,
  `isErgodicSemiflow_specialFlow_restrict`,
  `isErgodicSemiflow_specialFlow_suspensionMeasure`
- `specialPhaseSetL2`, `SpecialPhaseL2`,
  `specialFlowL2`,
  `specialPhaseL2MeasurableEquiv`,
  `specialPhaseL2Measure`,
  `instIsFiniteMeasureSpecialPhaseL2Measure`,
  `isProbabilityMeasure_specialPhaseL2Measure`,
  `measurePreserving_specialFlowL2`,
  `isErgodicSemiflow_specialFlowL2`,
  `dist_specialPhaseL2_eq`,
  `dist_specialPhaseL2_realSubtype_eq`,
  `dist_specialFlowL2_eq_abs_sub`,
  `exists_pos_forall_dist_specialFlowL2_eq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.13486v1`), Section 2
(`lines 91–95`; Russian text `lines 299–303`):
- Under-graph special flow phase space over a measurable base $A$ (in particular $A \subseteq
  \mathbb{R}$) with roof $r : A \to \mathbb{R}_+$ and gluing $(a, r(a)) \sim (P(a), 0)$:
  `zBirkhoffSum`, `nonExplodingBaseSet`,
  `zLapCount`,
  `specialFlow`, `SpecialPhaseL2`,
  `specialFlowL2`.
- Measure preservation and ergodicity of the special flow $T_t$:
  `measurePreserving_specialFlow_suspensionMeasure`,
  `isErgodicSemiflow_specialFlow_suspensionMeasure`,
  `measurePreserving_specialFlowL2`,
  `isErgodicSemiflow_specialFlowL2`.
- Planar Euclidean metric $\rho$ on the phase space and local isometric vertical motion
  $T_t(a, b) = (a, b + t)$: `dist_specialPhaseL2_eq`,
  `dist_specialPhaseL2_realSubtype_eq`,
  `specialFlow_eq_add_of_mem_Ico`,
  `dist_specialFlowL2_eq_abs_sub`,
  `exists_pos_forall_dist_specialFlowL2_eq`.

-/

@[expose] public section

namespace Papers.arxiv_2411_13486

open Dynamics Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Two-Sided `ℤ`-Birkhoff Sums and Non-Exploding Base Locus -/

section ZBirkhoffSum

variable {A : Type*}

/-- The two-sided `ℤ`-Birkhoff sum of `r : A → ℝ` over an invertible transformation `P : A ≃ A`,
agreeing with `birkhoffSum P r m.toNat a` for `0 ≤ m` and with
`-birkhoffSum P.symm r (-m).toNat (P.symm a)` for `m < 0`. -/
def zBirkhoffSum (P : A ≃ A) (r : A → ℝ) (m : ℤ) (a : A) : ℝ :=
  if 0 ≤ m then birkhoffSum P r m.toNat a
  else -birkhoffSum P.symm r (-m).toNat (P.symm a)

/-- Definitional unfolding of `zBirkhoffSum`. -/
theorem zBirkhoffSum_def (P : A ≃ A) (r : A → ℝ) (m : ℤ) (a : A) :
    zBirkhoffSum P r m a =
      if 0 ≤ m then birkhoffSum P r m.toNat a
      else -birkhoffSum P.symm r (-m).toNat (P.symm a) :=
  rfl

@[simp, grind =]
theorem zBirkhoffSum_zero (P : A ≃ A) (r : A → ℝ) (a : A) :
    zBirkhoffSum P r 0 a = 0 := by simp [zBirkhoffSum_def]

@[simp, grind =]
theorem zBirkhoffSum_natCast (P : A ≃ A) (r : A → ℝ) (n : ℕ) (a : A) :
    zBirkhoffSum P r (n : ℤ) a = birkhoffSum P r n a := by simp [zBirkhoffSum_def]

/-- Evaluation of `zBirkhoffSum` at a negated natural number `-(n :
ℤ)`. -/
theorem zBirkhoffSum_neg_natCast (P : A ≃ A) (r : A → ℝ) (n : ℕ) (a : A) :
    zBirkhoffSum P r (-(n : ℤ)) a = -birkhoffSum P.symm r n (P.symm a) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [zBirkhoffSum_def, ite_eq_right (by omega), neg_neg, Int.toNat_natCast]

/-- Evaluation of `zBirkhoffSum` at `1`. -/
theorem zBirkhoffSum_one (P : A ≃ A) (r : A → ℝ) (a : A) :
    zBirkhoffSum P r 1 a = r a := by simpa using zBirkhoffSum_natCast P r 1 a

/-- Evaluation of `zBirkhoffSum` at `-1`. -/
theorem zBirkhoffSum_neg_one (P : A ≃ A) (r : A → ℝ) (a : A) :
    zBirkhoffSum P r (-1) a = -r (P.symm a) := by simpa using zBirkhoffSum_neg_natCast P r 1 a

private lemma zpow_apply_natCast (P : A ≃ A) (n : ℕ) (a : A) :
    (P ^ (n : ℤ)) a = P^[n] a := by rw [zpow_natCast, Equiv.Perm.coe_pow]

private lemma zpow_apply_neg_succ (P : A ≃ A) (k : ℕ) (a : A) :
    (P ^ (-((k + 1 : ℕ) : ℤ))) a = P.symm^[k] (P.symm a) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.inv_def, Equiv.Perm.coe_pow,
    Function.iterate_succ_apply]

/-- Single-step forward recurrence for `zBirkhoffSum`. -/
theorem zBirkhoffSum_add_one (P : A ≃ A) (r : A → ℝ) (m : ℤ) (a : A) :
    zBirkhoffSum P r (m + 1) a = zBirkhoffSum P r m a + r ((P ^ m) a) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [← Nat.cast_one, ← Nat.cast_add, zBirkhoffSum_natCast, zBirkhoffSum_natCast,
      birkhoffSum_succ_apply, zpow_apply_natCast]
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp [zBirkhoffSum_one]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hm1 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      rw [hm1, zBirkhoffSum_neg_natCast, zBirkhoffSum_neg_natCast, birkhoffSum_succ_apply,
        zpow_apply_neg_succ]
      ring

/-- Exact `ℤ`-cocycle identity for `zBirkhoffSum`:
`zBirkhoffSum P r (m₁ + m₂) a = zBirkhoffSum P r m₁ a + zBirkhoffSum P r m₂ ((P ^ m₁) a)`. -/
theorem zBirkhoffSum_add (P : A ≃ A) (r : A → ℝ) (m₁ m₂ : ℤ) (a : A) :
    zBirkhoffSum P r (m₁ + m₂) a =
      zBirkhoffSum P r m₁ a + zBirkhoffSum P r m₂ ((P ^ m₁) a) := by
  induction m₂ using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hz : (P ^ (m₁ + (k : ℤ))) a = (P ^ (k : ℤ)) ((P ^ m₁) a) := by
      rw [add_comm m₁, zpow_add, Equiv.Perm.mul_apply]
    rw [← add_assoc, zBirkhoffSum_add_one, ih, hz, add_assoc, ← zBirkhoffSum_add_one]
  | pred k ih =>
    have hstep1 := zBirkhoffSum_add_one P r (m₁ + (-(k : ℤ) - 1)) a
    have hstep2 := zBirkhoffSum_add_one P r (-(k : ℤ) - 1) ((P ^ m₁) a)
    have h1 : m₁ + (-(k : ℤ) - 1) + 1 = m₁ + -(k : ℤ) := by ring
    have h2 : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by ring
    have hz : (P ^ (m₁ + (-(k : ℤ) - 1))) a = (P ^ (-(k : ℤ) - 1)) ((P ^ m₁) a) := by
      rw [add_comm m₁, zpow_add, Equiv.Perm.mul_apply]
    rw [h1, ih, hz] at hstep1
    rw [h2] at hstep2
    linarith

/-- Inversion identity for `zBirkhoffSum` under negation of the integer
horizon. -/
theorem zBirkhoffSum_neg (P : A ≃ A) (r : A → ℝ) (m : ℤ) (a : A) :
    zBirkhoffSum P r (-m) a = -zBirkhoffSum P r m ((P ^ (-m)) a) := by
  have h := zBirkhoffSum_add P r (-m) m a
  rw [neg_add_cancel, zBirkhoffSum_zero] at h
  linarith

/-- Strict monotonicity of `m ↦ zBirkhoffSum P r m a` along any `ℤ`-orbit where `r > 0`. -/
theorem strictMono_zBirkhoffSum {P : A ≃ A} {r : A → ℝ} {a : A}
    (hpos : ∀ k : ℤ, 0 < r ((P ^ k) a)) :
    StrictMono (fun m : ℤ ↦ zBirkhoffSum P r m a) :=
  strictMono_int_of_lt_succ fun m ↦ by rw [zBirkhoffSum_add_one]; linarith [hpos m]

private lemma monotone_birkhoffSum_of_orbit_nonneg {T : A → A} {r : A → ℝ} {a : A}
    (ha : ∀ k : ℕ, 0 ≤ r (T^[k] a)) :
    Monotone (fun n : ℕ ↦ birkhoffSum T r n a) :=
  monotone_nat_of_le_succ fun n ↦ by rw [birkhoffSum_succ_apply]; linarith [ha n]

/-- The non-exploding base locus of `P : A ≃ A` and roof `r : A → ℝ`: points `a : A` whose full
`ℤ`-orbit has strictly positive roof values and unbounded forward and backward Birkhoff sums. -/
def nonExplodingBaseSet (P : A ≃ A) (r : A → ℝ) : Set A :=
  {a : A | (∀ k : ℤ, 0 < r ((P ^ k) a)) ∧
    (∀ M : ℤ, ∃ n : ℕ, (M : ℝ) < birkhoffSum P r n a) ∧
    (∀ M : ℤ, ∃ n : ℕ, (M : ℝ) < birkhoffSum P.symm r n (P.symm a))}

/-- Definitional unfolding of `nonExplodingBaseSet`. -/
theorem nonExplodingBaseSet_def (P : A ≃ A) (r : A → ℝ) :
    nonExplodingBaseSet P r =
      {a : A | (∀ k : ℤ, 0 < r ((P ^ k) a)) ∧
        (∀ M : ℤ, ∃ n : ℕ, (M : ℝ) < birkhoffSum P r n a) ∧
        (∀ M : ℤ, ∃ n : ℕ, (M : ℝ) < birkhoffSum P.symm r n (P.symm a))} :=
  rfl

@[simp, grind =]
theorem mem_nonExplodingBaseSet_iff (P : A ≃ A) (r : A → ℝ) (a : A) :
    a ∈ nonExplodingBaseSet P r ↔
      (∀ k : ℤ, 0 < r ((P ^ k) a)) ∧
        (∀ M : ℤ, ∃ n : ℕ, (M : ℝ) < birkhoffSum P r n a) ∧
        (∀ M : ℤ, ∃ n : ℕ, (M : ℝ) < birkhoffSum P.symm r n (P.symm a)) :=
  Iff.rfl

/-- Strict positivity of `r` at every point along the `ℤ`-orbit of `a ∈ nonExplodingBaseSet P r`. -/
theorem pos_of_mem_nonExplodingBaseSet {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) (k : ℤ) : 0 < r ((P ^ k) a) := ha.1 k

/-- Strict positivity `0 < r a` at any `a ∈ nonExplodingBaseSet P r`. -/
theorem r_pos_of_mem_nonExplodingBaseSet {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) : 0 < r a := by simpa using ha.1 0

/-- Forward Birkhoff sums at `a ∈ nonExplodingBaseSet P r` exceed any real threshold `M : ℝ`. -/
theorem exists_lt_birkhoffSum_of_mem_nonExplodingBaseSet {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) (M : ℝ) :
    ∃ n : ℕ, M < birkhoffSum P r n a := by
  obtain ⟨K, hK⟩ := exists_int_gt M
  obtain ⟨n, hn⟩ := ha.2.1 K
  exact ⟨n, hK.trans hn⟩

/-- Backward Birkhoff sums at `a ∈ nonExplodingBaseSet P r` exceed any real threshold `M : ℝ`. -/
theorem exists_lt_symm_birkhoffSum_of_mem_nonExplodingBaseSet {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) (M : ℝ) :
    ∃ n : ℕ, M < birkhoffSum P.symm r n (P.symm a) := by
  obtain ⟨K, hK⟩ := exists_int_gt M
  obtain ⟨n, hn⟩ := ha.2.2 K
  exact ⟨n, hK.trans hn⟩

/-- Two-sided `zBirkhoffSum` at `a ∈ nonExplodingBaseSet P r` exceeds any real bound above. -/
theorem exists_lt_zBirkhoffSum_of_mem_nonExplodingBaseSet {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) (M : ℝ) :
    ∃ m : ℤ, M < zBirkhoffSum P r m a := by
  obtain ⟨n, hn⟩ := exists_lt_birkhoffSum_of_mem_nonExplodingBaseSet ha M
  exact ⟨(n : ℤ), by simpa using hn⟩

/-- Two-sided `zBirkhoffSum` at `a ∈ nonExplodingBaseSet P r` falls below any real bound below. -/
theorem exists_zBirkhoffSum_lt_of_mem_nonExplodingBaseSet {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) (M : ℝ) :
    ∃ m : ℤ, zBirkhoffSum P r m a < M := by
  obtain ⟨n, hn⟩ := exists_lt_symm_birkhoffSum_of_mem_nonExplodingBaseSet ha (-M)
  exact ⟨-(n : ℤ), by rw [zBirkhoffSum_neg_natCast]; linarith⟩

private lemma mem_nonExplodingBaseSet_apply_of_mem {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) : P a ∈ nonExplodingBaseSet P r := by
  refine ⟨fun k ↦ ?_, fun M ↦ ?_, fun M ↦ ?_⟩
  · have hz : (P ^ k) (P a) = (P ^ (k + 1)) a := by
      have h1 : P a = (P ^ (1 : ℤ)) a := (zpow_one P).symm ▸ rfl
      rw [h1, ← Equiv.Perm.mul_apply, ← zpow_add]
    rw [hz]; exact ha.1 (k + 1)
  · obtain ⟨n, hn⟩ := exists_lt_birkhoffSum_of_mem_nonExplodingBaseSet ha ((M : ℝ) + r a)
    have hpos : 0 < r (P^[n] a) := zpow_apply_natCast P n a ▸ ha.1 (n : ℤ)
    exact ⟨n, by linarith [birkhoffSum_succ_apply P r n a, birkhoffSum_succ_apply' P r n a]⟩
  · obtain ⟨n, hn⟩ := exists_lt_symm_birkhoffSum_of_mem_nonExplodingBaseSet ha ((M : ℝ) - r a)
    exact ⟨n + 1, by rw [P.symm_apply_apply, birkhoffSum_succ_apply']; linarith⟩

private lemma mem_nonExplodingBaseSet_symm_apply_of_mem {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) : P.symm a ∈ nonExplodingBaseSet P r := by
  refine ⟨fun k ↦ ?_, fun M ↦ ?_, fun M ↦ ?_⟩
  · have hz : (P ^ k) (P.symm a) = (P ^ (k - 1)) a := by
      have h1 : P.symm a = (P ^ (-1 : ℤ)) a := by simp [Equiv.Perm.inv_def]
      rw [h1, ← Equiv.Perm.mul_apply, ← zpow_add, sub_eq_add_neg]
    rw [hz]; exact ha.1 (k - 1)
  · obtain ⟨n, hn⟩ :=
      exists_lt_birkhoffSum_of_mem_nonExplodingBaseSet ha ((M : ℝ) - r (P.symm a))
    exact ⟨n + 1, by rw [birkhoffSum_succ_apply', P.apply_symm_apply]; linarith⟩
  · obtain ⟨n, hn⟩ :=
      exists_lt_symm_birkhoffSum_of_mem_nonExplodingBaseSet ha ((M : ℝ) + r (P.symm a))
    have hpos : 0 < r (P.symm^[n] (P.symm a)) :=
      zpow_apply_neg_succ P n a ▸ ha.1 (-((n + 1 : ℕ) : ℤ))
    exact ⟨n, by linarith [birkhoffSum_succ_apply P.symm r n (P.symm a),
      birkhoffSum_succ_apply' P.symm r n (P.symm a)]⟩

private lemma mem_nonExplodingBaseSet_zpow_of_mem {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) (m : ℤ) :
    (P ^ m) a ∈ nonExplodingBaseSet P r := by
  induction m using Int.induction_on with
  | zero => simpa using ha
  | succ k ih =>
    have hz : (P ^ ((k : ℤ) + 1)) a = P ((P ^ (k : ℤ)) a) := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact hz ▸ mem_nonExplodingBaseSet_apply_of_mem ih
  | pred k ih =>
    have hz : (P ^ (-(k : ℤ) - 1)) a = P.symm ((P ^ (-(k : ℤ))) a) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_def]
    exact hz ▸ mem_nonExplodingBaseSet_symm_apply_of_mem ih

/-- Exact `P ^ m`-invariance of `nonExplodingBaseSet` for every `m :
ℤ`. -/
@[grind =]
theorem mem_nonExplodingBaseSet_zpow_iff (P : A ≃ A) (r : A → ℝ) (m : ℤ) (a : A) :
    (P ^ m) a ∈ nonExplodingBaseSet P r ↔ a ∈ nonExplodingBaseSet P r := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_nonExplodingBaseSet_zpow_of_mem h m⟩
  have hback := mem_nonExplodingBaseSet_zpow_of_mem h (-m)
  rwa [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    at hback

/-- Exact `P`-invariance of `nonExplodingBaseSet`. -/
theorem mem_nonExplodingBaseSet_apply_iff (P : A ≃ A) (r : A → ℝ) (a : A) :
    P a ∈ nonExplodingBaseSet P r ↔ a ∈ nonExplodingBaseSet P r := by
  simpa using mem_nonExplodingBaseSet_zpow_iff P r 1 a

/-- Exact `P.symm`-invariance of `nonExplodingBaseSet`. -/
theorem mem_nonExplodingBaseSet_symm_apply_iff (P : A ≃ A) (r : A → ℝ) (a : A) :
    P.symm a ∈ nonExplodingBaseSet P r ↔ a ∈ nonExplodingBaseSet P r := by
  simpa [Equiv.Perm.inv_def] using mem_nonExplodingBaseSet_zpow_iff P r (-1) a
end ZBirkhoffSum

section NonExplodingMeasure

variable {A : Type*} [MeasurableSpace A]

private lemma measurable_zpow_apply (P : A ≃ᵐ A) (k : ℤ) :
    Measurable (fun a : A ↦ (P.toEquiv ^ k) a) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · have h_eq : (fun a : A ↦ (P.toEquiv ^ (n : ℤ)) a) = (⇑P)^[n] :=
      funext (zpow_apply_natCast P.toEquiv n)
    exact h_eq ▸ P.measurable.iterate n
  · rcases n.eq_zero_or_pos with rfl | hn
    · exact measurable_id
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have h_eq : (fun a : A ↦ (P.toEquiv ^ (-((m + 1 : ℕ) : ℤ))) a) = (⇑P.symm)^[m + 1] := by
        ext a; rw [zpow_apply_neg_succ, ← Function.iterate_succ_apply]; rfl
      exact h_eq ▸ P.symm.measurable.iterate (m + 1)

private lemma measurable_birkhoffSum_of_measurable {T : A → A} (hT : Measurable T) {r : A → ℝ}
    (hr : Measurable r) (n : ℕ) : Measurable (birkhoffSum T r n) := by
  induction n with
  | zero => rw [birkhoffSum_zero]; exact measurable_const
  | succ n ih => rw [birkhoffSum_succ]; exact ih.add (hr.comp (hT.iterate n))

private lemma measurable_zBirkhoffSum (P : A ≃ᵐ A) {r : A → ℝ} (hr : Measurable r) (m : ℤ) :
    Measurable (zBirkhoffSum P.toEquiv r m) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · have h_eq : zBirkhoffSum P.toEquiv r (n : ℤ) = birkhoffSum P r n :=
      funext (zBirkhoffSum_natCast P.toEquiv r n)
    exact h_eq ▸ measurable_birkhoffSum_of_measurable P.measurable hr n
  · have h_eq : zBirkhoffSum P.toEquiv r (-(n : ℤ)) =
        fun a ↦ -birkhoffSum P.symm r n (P.symm a) :=
      funext (zBirkhoffSum_neg_natCast P.toEquiv r n)
    exact h_eq ▸ ((measurable_birkhoffSum_of_measurable P.symm.measurable hr n).comp
      P.symm.measurable).neg

/-- Measurability of `nonExplodingBaseSet` for a measurable equivalence `P
: A ≃ᵐ A`
and measurable roof `r : A → ℝ`. -/
@[measurability]
theorem measurableSet_nonExplodingBaseSet (P : A ≃ᵐ A) {r : A → ℝ} (hr : Measurable r) :
    MeasurableSet (nonExplodingBaseSet P.toEquiv r) := by
  have h_eq : nonExplodingBaseSet P.toEquiv r =
      (⋂ k : ℤ, {a : A | 0 < r ((P.toEquiv ^ k) a)}) ∩
      ((⋂ M : ℤ, ⋃ n : ℕ, {a : A | (M : ℝ) < birkhoffSum P r n a}) ∩
        (⋂ M : ℤ, ⋃ n : ℕ, {a : A | (M : ℝ) < birkhoffSum P.symm r n (P.symm a)})) := by
    ext a; simp [mem_nonExplodingBaseSet_iff]
  rw [h_eq]
  refine (MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const (hr.comp (measurable_zpow_apply P k))).inter ?_
  refine (MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun n ↦
      measurableSet_lt measurable_const
        (measurable_birkhoffSum_of_measurable P.measurable hr n)).inter ?_
  exact MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun n ↦
    measurableSet_lt measurable_const
      ((measurable_birkhoffSum_of_measurable P.symm.measurable hr n).comp P.symm.measurable)

private lemma measurePreserving_zpow_apply {μ : Measure A} (P : A ≃ᵐ A)
    (hP : MeasurePreserving P μ μ) (k : ℤ) :
    MeasurePreserving (fun a : A ↦ (P.toEquiv ^ k) a) μ μ := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · have h_eq : (fun a : A ↦ (P.toEquiv ^ (n : ℤ)) a) = (⇑P)^[n] :=
      funext (zpow_apply_natCast P.toEquiv n)
    exact h_eq ▸ hP.iterate n
  · rcases n.eq_zero_or_pos with rfl | hn
    · exact MeasurePreserving.id μ
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have h_eq : (fun a : A ↦ (P.toEquiv ^ (-((m + 1 : ℕ) : ℤ))) a) = (⇑P.symm)^[m + 1] := by
        ext a; rw [zpow_apply_neg_succ, ← Function.iterate_succ_apply]; rfl
      exact h_eq ▸ (hP.symm P).iterate (m + 1)

private lemma ae_forall_exists_lt_birkhoffSum {μ : Measure A} [IsFiniteMeasure μ] {T : A → A}
    (hT : MeasurePreserving T μ μ) {r : A → ℝ} (hr_meas : Measurable r)
    (hr_pos : ∀ᵐ a ∂μ, 0 < r a) :
    ∀ᵐ a ∂μ, ∀ M : ℤ, ∃ n : ℕ, (M : ℝ) < birkhoffSum T r n a := by
  have h_orb_nn : ∀ᵐ a ∂μ, ∀ k : ℕ, 0 ≤ r (T^[k] a) :=
    ae_all_iff.mpr fun k ↦ ((hT.iterate k).quasiMeasurePreserving.ae hr_pos).mono fun _ h ↦ h.le
  have h_rec : ∀ᵐ a ∂μ, ∀ j : ℕ, ((j : ℝ) + 1)⁻¹ ≤ r a →
      ∃ᶠ k : ℕ in atTop, ((j : ℝ) + 1)⁻¹ ≤ r (T^[k] a) :=
    ae_all_iff.mpr fun j ↦ hT.conservative.ae_mem_imp_frequently_image_mem
      (measurableSet_le measurable_const hr_meas).nullMeasurableSet
  filter_upwards [hr_pos, h_orb_nn, h_rec] with a ha_pos ha_nn ha_rec M
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt ha_pos
  rw [one_div] at hj
  set ε : ℝ := ((j : ℝ) + 1)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hfreq : ∃ᶠ k : ℕ in atTop, ε ≤ r (T^[k] a) := ha_rec j hj.le
  have h_unb : ∀ K : ℕ, ∃ n : ℕ, (K : ℝ) * ε ≤ birkhoffSum T r n a := fun K ↦ by
    induction K with
    | zero => exact ⟨0, by simp⟩
    | succ K ih =>
      obtain ⟨n₀, hn₀⟩ := ih
      obtain ⟨n, hn_ge, hn_ε⟩ := frequently_atTop.mp hfreq n₀
      refine ⟨n + 1, ?_⟩
      have h_mono := monotone_birkhoffSum_of_orbit_nonneg ha_nn hn_ge
      rw [birkhoffSum_succ_apply, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) / ε)
  obtain ⟨n, hn⟩ := h_unb (K + 1)
  have h1 : (M : ℝ) < (K : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hK
  have h2 : (K : ℝ) * ε < ((K + 1 : ℕ) : ℝ) * ε := by rw [Nat.cast_add, Nat.cast_one]; linarith
  exact ⟨n, (h1.trans h2).trans_le hn⟩

/-- On a finite measure space, if `P : A ≃ᵐ A` preserves `μ` and `r : A → ℝ` is measurable and
`μ`-almost everywhere positive, then `μ`-almost every base point lies in
`nonExplodingBaseSet P.toEquiv r`. -/
theorem ae_mem_nonExplodingBaseSet {μ : Measure A} [IsFiniteMeasure μ] (P : A ≃ᵐ A)
    (hP : MeasurePreserving P μ μ) {r : A → ℝ} (hr_meas : Measurable r)
    (hr_pos : ∀ᵐ a ∂μ, 0 < r a) :
    ∀ᵐ a ∂μ, a ∈ nonExplodingBaseSet P.toEquiv r := by
  have h_orb : ∀ᵐ a ∂μ, ∀ k : ℤ, 0 < r ((P.toEquiv ^ k) a) :=
    ae_all_iff.mpr fun k ↦ (measurePreserving_zpow_apply P hP k).quasiMeasurePreserving.ae hr_pos
  have h_fwd := ae_forall_exists_lt_birkhoffSum hP hr_meas hr_pos
  have h_bwd : ∀ᵐ a ∂μ, ∀ M : ℤ, ∃ n : ℕ, (M : ℝ) < birkhoffSum P.symm r n (P.symm a) :=
    (hP.symm P).quasiMeasurePreserving.ae
      (ae_forall_exists_lt_birkhoffSum (hP.symm P) hr_meas hr_pos)
  filter_upwards [h_orb, h_fwd, h_bwd] with a h1 h2 h3
  exact ⟨h1, h2, h3⟩
end NonExplodingMeasure

/-! ### Two-Sided Lap Counter and Two-Sided Special Flow -/

section SpecialFlow

variable {A : Type*}

private lemma zBirkhoffSum_bounds_unique {P : A ≃ A} {r : A → ℝ} {a : A}
    (hpos : ∀ k : ℤ, 0 < r ((P ^ k) a)) {u : ℝ} {m₁ m₂ : ℤ}
    (hm₁ : zBirkhoffSum P r m₁ a ≤ u ∧ u < zBirkhoffSum P r (m₁ + 1) a)
    (hm₂ : zBirkhoffSum P r m₂ a ≤ u ∧ u < zBirkhoffSum P r (m₂ + 1) a) :
    m₁ = m₂ := by
  have hmono := (strictMono_zBirkhoffSum hpos).monotone
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · linarith [hmono (Int.add_one_le_iff.mpr hlt)]
  · rfl
  · linarith [hmono (Int.add_one_le_iff.mpr hgt)]

private lemma nat_find_birkhoffSum_bounds {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) {u : ℝ} (hu : 0 ≤ u) :
    ∃ hex : ∃ n : ℕ, u < birkhoffSum P r (n + 1) a,
      zBirkhoffSum P r (@Nat.find _ (fun _ ↦ Classical.propDecidable _) hex : ℤ) a ≤ u ∧
        u < zBirkhoffSum P r ((@Nat.find _ (fun _ ↦ Classical.propDecidable _) hex : ℤ) + 1) a := by
  classical
  have hex : ∃ n : ℕ, u < birkhoffSum P r (n + 1) a := by
    obtain ⟨n, hn⟩ := exists_lt_birkhoffSum_of_mem_nonExplodingBaseSet ha u
    exact ⟨n, hn.trans (by rw [birkhoffSum_succ_apply, ← zpow_apply_natCast]; linarith [ha.1 n])⟩
  refine ⟨hex, ?_, ?_⟩
  · rw [zBirkhoffSum_natCast]
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, birkhoffSum_zero_apply]; exact hu
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      exact hk ▸ not_lt.mp (Nat.find_min hex (by omega))
  · have hcast : (Nat.find hex : ℤ) + 1 = ((Nat.find hex + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, zBirkhoffSum_natCast]
    exact Nat.find_spec hex

/-- Unique two-sided Birkhoff-sum bracket theorem: for every `a ∈ nonExplodingBaseSet P r` and
every `u : ℝ`, there exists a unique `m : ℤ` with
`zBirkhoffSum P r m a ≤ u ∧ u < zBirkhoffSum P r (m + 1) a`. -/
theorem existsUnique_zBirkhoffSum_bounds {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) (u : ℝ) :
    ∃! m : ℤ, zBirkhoffSum P r m a ≤ u ∧ u < zBirkhoffSum P r (m + 1) a := by
  classical
  by_cases hu : 0 ≤ u
  · obtain ⟨hex, h_le, h_lt⟩ := nat_find_birkhoffSum_bounds ha hu
    exact ⟨(Nat.find hex : ℤ), ⟨h_le, h_lt⟩,
      fun m hm ↦ zBirkhoffSum_bounds_unique ha.1 hm ⟨h_le, h_lt⟩⟩
  · have hu_lt : u < 0 := lt_of_not_ge hu
    have hex : ∃ k : ℕ, -u ≤ birkhoffSum P.symm r (k + 1) (P.symm a) := by
      obtain ⟨n, hn⟩ := exists_lt_symm_birkhoffSum_of_mem_nonExplodingBaseSet ha (-u)
      refine ⟨n, hn.le.trans ?_⟩
      rw [birkhoffSum_succ_apply, ← zpow_apply_neg_succ]
      linarith [ha.1 (-((n + 1 : ℕ) : ℤ))]
    let k₀ : ℕ := Nat.find hex
    have h_le : zBirkhoffSum P r (-((k₀ + 1 : ℕ) : ℤ)) a ≤ u := by
      rw [zBirkhoffSum_neg_natCast]; linarith [Nat.find_spec hex]
    have h_lt : u < zBirkhoffSum P r (-((k₀ + 1 : ℕ) : ℤ) + 1) a := by
      have hm1 : -((k₀ + 1 : ℕ) : ℤ) + 1 = -(k₀ : ℤ) := by push_cast; ring
      rw [hm1, zBirkhoffSum_neg_natCast]
      rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
      · rw [h0, birkhoffSum_zero_apply]; linarith
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hmin : birkhoffSum P.symm r (j + 1) (P.symm a) < -u :=
          lt_of_not_ge (Nat.find_min hex (by omega))
        rw [hj]; linarith
    exact ⟨-((k₀ + 1 : ℕ) : ℤ), ⟨h_le, h_lt⟩,
      fun m hm ↦ zBirkhoffSum_bounds_unique ha.1 hm ⟨h_le, h_lt⟩⟩

/-- Two-sided integer lap counter `zLapCount P r a u ∈ ℤ`, returning the unique `m : ℤ` with
`zBirkhoffSum P r m a ≤ u < zBirkhoffSum P r (m + 1) a` when `a ∈ nonExplodingBaseSet P r`, and
`0` otherwise. -/
noncomputable def zLapCount (P : A ≃ A) (r : A → ℝ) (a : A) (u : ℝ) : ℤ :=
  @dite _ (a ∈ nonExplodingBaseSet P r) (Classical.propDecidable _)
    (fun ha ↦ (existsUnique_zBirkhoffSum_bounds ha u).choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `zLapCount`. -/
theorem zLapCount_def (P : A ≃ A) (r : A → ℝ) (a : A) (u : ℝ) :
    zLapCount P r a u =
      @dite _ (a ∈ nonExplodingBaseSet P r) (Classical.propDecidable _)
        (fun ha ↦ (existsUnique_zBirkhoffSum_bounds ha u).choose)
        (fun _ ↦ 0) :=
  rfl

/-- Bracket specification of `zLapCount` on
`nonExplodingBaseSet`. -/
theorem zLapCount_spec {P : A ≃ A} {r : A → ℝ} {a : A} (ha : a ∈ nonExplodingBaseSet P r)
    (u : ℝ) :
    zBirkhoffSum P r (zLapCount P r a u) a ≤ u ∧
      u < zBirkhoffSum P r (zLapCount P r a u + 1) a := by
  classical
  have h_eq : zLapCount P r a u = (existsUnique_zBirkhoffSum_bounds ha u).choose := by
    rw [zLapCount_def]; exact dite_eq_left ha
  exact h_eq ▸ (existsUnique_zBirkhoffSum_bounds ha u).choose_spec.1

/-- Outside `nonExplodingBaseSet`,
`zLapCount` evaluates to `0`. -/
theorem zLapCount_of_notMem {P : A ≃ A} {r : A → ℝ} {a : A} (ha : a ∉ nonExplodingBaseSet P r)
    (u : ℝ) : zLapCount P r a u = 0 := by
  classical
  rw [zLapCount_def]; exact dite_eq_right ha

/-- Characterization of `zLapCount P r a u = m` via two-sided Birkhoff-sum bracket bounds when
`a ∈ nonExplodingBaseSet P r`. -/
theorem zLapCount_eq_iff {P : A ≃ A} {r : A → ℝ} {a : A} (ha : a ∈ nonExplodingBaseSet P r)
    (u : ℝ) (m : ℤ) :
    zLapCount P r a u = m ↔
      zBirkhoffSum P r m a ≤ u ∧ u < zBirkhoffSum P r (m + 1) a :=
  ⟨fun h ↦ h ▸ zLapCount_spec ha u,
    fun hm ↦ zBirkhoffSum_bounds_unique ha.1 (zLapCount_spec ha u) hm⟩

@[simp, grind =]
theorem zLapCount_eq_zero_of_mem_Ico (P : A ≃ A) (r : A → ℝ) (a : A) {u : ℝ}
    (hu : u ∈ Ico 0 (r a)) : zLapCount P r a u = 0 := by
  by_cases ha : a ∈ nonExplodingBaseSet P r
  · rw [zLapCount_eq_iff ha u 0, zBirkhoffSum_zero, zero_add, zBirkhoffSum_one]; exact hu
  · exact zLapCount_of_notMem ha u

/-- When `a ∈ nonExplodingBaseSet P r` and `0 ≤ u`, `zLapCount` agrees
with the cast of
the forward `ℕ`-valued `Dynamics.lapCount`. -/
theorem zLapCount_eq_lapCount_of_nonneg {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) {u : ℝ} (hu : 0 ≤ u) :
    zLapCount P r a u = (lapCount P r a u : ℤ) := by
  classical
  obtain ⟨hex, h_le, h_lt⟩ := nat_find_birkhoffSum_bounds ha hu
  have h_lap : lapCount P r a u = Nat.find hex := by rw [lapCount_def]; exact dite_eq_left hex
  rw [h_lap, zLapCount_eq_iff ha u]
  exact ⟨h_le, h_lt⟩

/-- The two-sided special flow `Φ_r^t : A × ℝ → A × ℝ` over `P : A ≃ A` and roof `r : A → ℝ`,
acting by `((P ^ m) p.1, p.2 + t - zBirkhoffSum P r m p.1)` with `m = zLapCount P r p.1 (p.2 + t)`
on `{p ∈ specialPhaseSpace r | p.1 ∈ nonExplodingBaseSet P r}`, and fixing points outside that
locus. -/
noncomputable def specialFlow (P : A ≃ A) (r : A → ℝ) (t : ℝ) (p : A × ℝ) : A × ℝ :=
  @ite _ (p ∈ specialPhaseSpace r ∧ p.1 ∈ nonExplodingBaseSet P r) (Classical.propDecidable _)
    (let m := zLapCount P r p.1 (p.2 + t)
     ((P ^ m) p.1, p.2 + t - zBirkhoffSum P r m p.1))
    p

/-- Definitional unfolding of `specialFlow`. -/
theorem specialFlow_def (P : A ≃ A) (r : A → ℝ) (t : ℝ) (p : A × ℝ) :
    specialFlow P r t p =
      @ite _ (p ∈ specialPhaseSpace r ∧ p.1 ∈ nonExplodingBaseSet P r) (Classical.propDecidable _)
        (let m := zLapCount P r p.1 (p.2 + t)
         ((P ^ m) p.1, p.2 + t - zBirkhoffSum P r m p.1))
        p :=
  rfl

/-- Evaluation of `specialFlow` when `p ∈ specialPhaseSpace r` and
`p.1 ∈ nonExplodingBaseSet P r`. -/
theorem specialFlow_of_mem {P : A ≃ A} {r : A → ℝ} (t : ℝ) {p : A × ℝ}
    (hp : p ∈ specialPhaseSpace r) (ha : p.1 ∈ nonExplodingBaseSet P r) :
    specialFlow P r t p =
      ((P ^ zLapCount P r p.1 (p.2 + t)) p.1,
        p.2 + t - zBirkhoffSum P r (zLapCount P r p.1 (p.2 + t)) p.1) := by
  classical
  rw [specialFlow_def]; exact ite_eq_left ⟨hp, ha⟩

/-- Outside `specialPhaseSpace r ∩ (Prod.fst ⁻¹' nonExplodingBaseSet P r)`,
`specialFlow` acts as the identity. -/
theorem specialFlow_of_notMem {P : A ≃ A} {r : A → ℝ} (t : ℝ) {p : A × ℝ}
    (h : ¬ (p ∈ specialPhaseSpace r ∧ p.1 ∈ nonExplodingBaseSet P r)) :
    specialFlow P r t p = p := by
  classical
  rw [specialFlow_def]; exact ite_eq_right h

@[simp, grind =]
theorem specialFlow_zero (P : A ≃ A) (r : A → ℝ) (p : A × ℝ) :
    specialFlow P r 0 p = p := by
  by_cases h : p ∈ specialPhaseSpace r ∧ p.1 ∈ nonExplodingBaseSet P r
  · rw [specialFlow_of_mem 0 h.1 h.2, add_zero,
      zLapCount_eq_zero_of_mem_Ico P r p.1 ((mem_specialPhaseSpace_iff r p).mp h.1),
      zpow_zero, Equiv.Perm.one_apply, zBirkhoffSum_zero, sub_zero]
  · exact specialFlow_of_notMem 0 h

private lemma specialFlow_mem_good_of_mem {P : A ≃ A} {r : A → ℝ} (t : ℝ) {p : A × ℝ}
    (hp : p ∈ specialPhaseSpace r) (ha : p.1 ∈ nonExplodingBaseSet P r) :
    specialFlow P r t p ∈ specialPhaseSpace r ∧
      (specialFlow P r t p).1 ∈ nonExplodingBaseSet P r := by
  rw [specialFlow_of_mem t hp ha]
  obtain ⟨h_le, h_lt⟩ := zLapCount_spec ha (p.2 + t)
  rw [zBirkhoffSum_add_one] at h_lt
  exact ⟨(mem_specialPhaseSpace_iff r _).mpr ⟨by dsimp only; linarith, by dsimp only; linarith⟩,
    (mem_nonExplodingBaseSet_zpow_iff P r _ p.1).mpr ha⟩

/-- Exact additive `ℝ`-group action law for `specialFlow`:
`specialFlow P r (t₁ + t₂) p = specialFlow P r t₂ (specialFlow P r t₁ p)` for all `t₁, t₂ : ℝ`
and `p : A × ℝ`. -/
theorem specialFlow_add (P : A ≃ A) (r : A → ℝ) (t₁ t₂ : ℝ) (p : A × ℝ) :
    specialFlow P r (t₁ + t₂) p = specialFlow P r t₂ (specialFlow P r t₁ p) := by
  by_cases h : p ∈ specialPhaseSpace r ∧ p.1 ∈ nonExplodingBaseSet P r
  · obtain ⟨hp₁, ha₁⟩ := specialFlow_mem_good_of_mem t₁ h.1 h.2
    rw [specialFlow_of_mem (t₁ + t₂) h.1 h.2, specialFlow_of_mem t₂ hp₁ ha₁]
    set m₁ := zLapCount P r p.1 (p.2 + t₁)
    set q := specialFlow P r t₁ p
    have hq_eq : q = ((P ^ m₁) p.1, p.2 + t₁ - zBirkhoffSum P r m₁ p.1) :=
      specialFlow_of_mem t₁ h.1 h.2
    have hq_fst : q.1 = (P ^ m₁) p.1 := congrArg Prod.fst hq_eq
    have hq_snd : q.2 = p.2 + t₁ - zBirkhoffSum P r m₁ p.1 := congrArg Prod.snd hq_eq
    set m₂ := zLapCount P r q.1 (q.2 + t₂)
    obtain ⟨h_le₂, h_lt₂⟩ := zLapCount_spec ha₁ (q.2 + t₂)
    have hm_sum : zLapCount P r p.1 (p.2 + (t₁ + t₂)) = m₁ + m₂ := by
      rw [zLapCount_eq_iff h.2 (p.2 + (t₁ + t₂)) (m₁ + m₂)]
      refine ⟨?_, ?_⟩
      · rw [zBirkhoffSum_add, ← hq_fst]; linarith [h_le₂, hq_snd]
      · rw [add_assoc m₁ m₂ 1, zBirkhoffSum_add, ← hq_fst]; linarith [h_lt₂, hq_snd]
    rw [hm_sum]
    refine Prod.ext ?_ ?_
    · rw [hq_fst, add_comm m₁ m₂, zpow_add, Equiv.Perm.mul_apply]
    · rw [zBirkhoffSum_add, ← hq_fst, hq_snd]; ring
  · rw [specialFlow_of_notMem (t₁ + t₂) h, specialFlow_of_notMem t₁ h, specialFlow_of_notMem t₂ h]

@[simp, grind =]
theorem specialFlow_neg_apply_self (P : A ≃ A) (r : A → ℝ) (t : ℝ) (p : A × ℝ) :
    specialFlow P r (-t) (specialFlow P r t p) = p := by
  rw [← specialFlow_add, add_neg_cancel, specialFlow_zero]

@[simp, grind =]
theorem specialFlow_apply_neg_self (P : A ≃ A) (r : A → ℝ) (t : ℝ) (p : A × ℝ) :
    specialFlow P r t (specialFlow P r (-t) p) = p := by
  rw [← specialFlow_add, neg_add_cancel, specialFlow_zero]

/-- Exact invariance of `Dynamics.specialPhaseSpace r` under `specialFlow
P r t` for
every `t : ℝ`. -/
@[grind =]
theorem specialFlow_mem_specialPhaseSpace_iff (P : A ≃ A) (r : A → ℝ) (t : ℝ) (p : A × ℝ) :
    specialFlow P r t p ∈ specialPhaseSpace r ↔ p ∈ specialPhaseSpace r := by
  have h_fwd : ∀ (s : ℝ) (q : A × ℝ), q ∈ specialPhaseSpace r →
      specialFlow P r s q ∈ specialPhaseSpace r := fun s q hq ↦ by
    by_cases ha : q.1 ∈ nonExplodingBaseSet P r
    · exact (specialFlow_mem_good_of_mem s hq ha).1
    · rwa [specialFlow_of_notMem s (fun h ↦ ha h.2)]
  exact ⟨fun h ↦ by simpa using h_fwd (-t) (specialFlow P r t p) h, h_fwd t p⟩

/-- For nonnegative times `0 ≤ t`, `specialFlow` agrees with
`Dynamics.specialSemiflow`
on `{p ∈ specialPhaseSpace r | p.1 ∈ nonExplodingBaseSet P r}`. -/
theorem specialFlow_eq_specialSemiflow_of_nonneg {P : A ≃ A} {r : A → ℝ} {t : ℝ} (ht : 0 ≤ t)
    {p : A × ℝ} (hp : p ∈ specialPhaseSpace r) (ha : p.1 ∈ nonExplodingBaseSet P r) :
    specialFlow P r t p = specialSemiflow P r t p := by
  have hu : 0 ≤ p.2 + t := add_nonneg ((mem_specialPhaseSpace_iff r p).mp hp).1 ht
  rw [specialFlow_of_mem t hp ha, zLapCount_eq_lapCount_of_nonneg ha hu, zpow_apply_natCast,
    zBirkhoffSum_natCast, specialSemiflow_def]

/-- Local vertical-translation formula: when `p ∈ specialPhaseSpace r`,
`p.1 ∈ nonExplodingBaseSet P r`, and `p.2 + t ∈ Ico 0 (r p.1)`,
`specialFlow P r t p = (p.1, p.2 + t)`. -/
theorem specialFlow_eq_add_of_mem_Ico {P : A ≃ A} {r : A → ℝ} {t : ℝ} {p : A × ℝ}
    (hp : p ∈ specialPhaseSpace r) (ha : p.1 ∈ nonExplodingBaseSet P r)
    (ht : p.2 + t ∈ Ico 0 (r p.1)) :
    specialFlow P r t p = (p.1, p.2 + t) := by
  rw [specialFlow_of_mem t hp ha, zLapCount_eq_zero_of_mem_Ico P r p.1 ht, zpow_zero,
    Equiv.Perm.one_apply, zBirkhoffSum_zero, sub_zero]

/-- Base gluing identity at the roof: for `a ∈ nonExplodingBaseSet P r`, flowing from `(a, 0)` for
time `r a` lands at `(P a, 0)`. -/
theorem specialFlow_roof_apply {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) :
    specialFlow P r (r a) (a, 0) = (P a, 0) := by
  have hp : (a, (0 : ℝ)) ∈ specialPhaseSpace r :=
    (mem_specialPhaseSpace_iff r (a, 0)).mpr ⟨le_rfl, r_pos_of_mem_nonExplodingBaseSet ha⟩
  have hm : zLapCount P r a (0 + r a) = 1 := by
    rw [zero_add, zLapCount_eq_iff ha (r a) 1, zBirkhoffSum_one, zBirkhoffSum_add_one,
      zBirkhoffSum_one]
    exact ⟨le_rfl, lt_add_of_pos_right _ (ha.1 1)⟩
  rw [specialFlow_of_mem (r a) hp ha, hm, zpow_one, zBirkhoffSum_one, zero_add, sub_self]

/-- Base return identity at two-sided Birkhoff-sum times `zBirkhoffSum P r m a` (`m : ℤ`) for
`a ∈ nonExplodingBaseSet P r`. -/
theorem specialFlow_zBirkhoffSum {P : A ≃ A} {r : A → ℝ} {a : A}
    (ha : a ∈ nonExplodingBaseSet P r) (m : ℤ) :
    specialFlow P r (zBirkhoffSum P r m a) (a, 0) = ((P ^ m) a, 0) := by
  have hp : (a, (0 : ℝ)) ∈ specialPhaseSpace r :=
    (mem_specialPhaseSpace_iff r (a, 0)).mpr ⟨le_rfl, r_pos_of_mem_nonExplodingBaseSet ha⟩
  have hm : zLapCount P r a (0 + zBirkhoffSum P r m a) = m := by
    rw [zero_add, zLapCount_eq_iff ha _ m, zBirkhoffSum_add_one]
    exact ⟨le_rfl, lt_add_of_pos_right _ (ha.1 m)⟩
  rw [specialFlow_of_mem _ hp ha, hm, zero_add, sub_self]
end SpecialFlow

section SpecialFlowMeasurable

variable {A : Type*} [MeasurableSpace A]

/-- Joint Borel measurability of `(a, u) ↦ zLapCount P.toEquiv r a u` on `A × ℝ`. -/
theorem measurable_zLapCount (P : A ≃ᵐ A) {r : A → ℝ} (hr : Measurable r) :
    Measurable (fun q : A × ℝ ↦ zLapCount P.toEquiv r q.1 q.2) := by
  have h_ne := measurableSet_nonExplodingBaseSet P hr
  refine measurable_to_countable' fun m ↦ ?_
  have h_br : MeasurableSet
      {q : A × ℝ | zBirkhoffSum P.toEquiv r m q.1 ≤ q.2 ∧
        q.2 < zBirkhoffSum P.toEquiv r (m + 1) q.1} :=
    (measurableSet_le ((measurable_zBirkhoffSum P hr m).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((measurable_zBirkhoffSum P hr (m + 1)).comp measurable_fst))
  by_cases hm0 : m = 0
  · subst hm0
    have h_eq : (fun q : A × ℝ ↦ zLapCount P.toEquiv r q.1 q.2) ⁻¹' {0} =
        (Prod.fst ⁻¹' (nonExplodingBaseSet P.toEquiv r)ᶜ) ∪
          ((Prod.fst ⁻¹' nonExplodingBaseSet P.toEquiv r) ∩
            {q : A × ℝ | zBirkhoffSum P.toEquiv r 0 q.1 ≤ q.2 ∧
              q.2 < zBirkhoffSum P.toEquiv r (0 + 1) q.1}) := by
      ext q
      by_cases hq : q.1 ∈ nonExplodingBaseSet P.toEquiv r
      · simp [hq, zLapCount_eq_iff hq]
      · simp [hq, zLapCount_of_notMem hq]
    exact h_eq ▸ (measurable_fst h_ne.compl).union ((measurable_fst h_ne).inter h_br)
  · have h_eq : (fun q : A × ℝ ↦ zLapCount P.toEquiv r q.1 q.2) ⁻¹' {m} =
        (Prod.fst ⁻¹' nonExplodingBaseSet P.toEquiv r) ∩
          {q : A × ℝ | zBirkhoffSum P.toEquiv r m q.1 ≤ q.2 ∧
            q.2 < zBirkhoffSum P.toEquiv r (m + 1) q.1} := by
      ext q
      by_cases hq : q.1 ∈ nonExplodingBaseSet P.toEquiv r
      · simp [hq, zLapCount_eq_iff hq]
      · simp [hq, zLapCount_of_notMem hq, Ne.symm hm0]
    exact h_eq ▸ (measurable_fst h_ne).inter h_br

/-- Joint Borel measurability of `(t, p) ↦ specialFlow P.toEquiv r t p` on `ℝ × (A × ℝ)`. -/
theorem measurable_specialFlow_uncurry (P : A ≃ᵐ A) {r : A → ℝ} (hr : Measurable r) :
    Measurable (Function.uncurry (specialFlow P.toEquiv r)) := by
  have h_good : MeasurableSet
      {q : ℝ × (A × ℝ) | q.2 ∈ specialPhaseSpace r ∧
        q.2.1 ∈ nonExplodingBaseSet P.toEquiv r} :=
    (measurable_snd (measurableSet_specialPhaseSpace hr)).inter
      ((measurable_fst.comp measurable_snd) (measurableSet_nonExplodingBaseSet P hr))
  let L : ℝ × (A × ℝ) → ℤ := fun q ↦ zLapCount P.toEquiv r q.2.1 (q.2.2 + q.1)
  have hL : Measurable L :=
    (measurable_zLapCount P hr).comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).add measurable_fst))
  have h_fst : Measurable (fun q : ℝ × (A × ℝ) ↦ (P.toEquiv ^ L q) q.2.1) :=
    (measurable_from_prod_countable_right
      (f := fun w : ℤ × (ℝ × (A × ℝ)) ↦ (P.toEquiv ^ w.1) w.2.2.1)
      fun m ↦ (measurable_zpow_apply P m).comp (measurable_fst.comp measurable_snd)).comp
      (hL.prodMk measurable_id)
  have h_birk : Measurable (fun q : ℝ × (A × ℝ) ↦ zBirkhoffSum P.toEquiv r (L q) q.2.1) :=
    (measurable_from_prod_countable_right
      (f := fun w : ℤ × (ℝ × (A × ℝ)) ↦ zBirkhoffSum P.toEquiv r w.1 w.2.2.1)
      fun m ↦ (measurable_zBirkhoffSum P hr m).comp (measurable_fst.comp measurable_snd)).comp
      (hL.prodMk measurable_id)
  have h_snd : Measurable
      (fun q : ℝ × (A × ℝ) ↦ q.2.2 + q.1 - zBirkhoffSum P.toEquiv r (L q) q.2.1) :=
    ((measurable_snd.comp measurable_snd).add measurable_fst).sub h_birk
  have h_eq : Function.uncurry (specialFlow P.toEquiv r) = fun q : ℝ × (A × ℝ) ↦
      @ite _ (q ∈ {w : ℝ × (A × ℝ) | w.2 ∈ specialPhaseSpace r ∧
          w.2.1 ∈ nonExplodingBaseSet P.toEquiv r})
        (Classical.propDecidable _)
        ((P.toEquiv ^ L q) q.2.1, q.2.2 + q.1 - zBirkhoffSum P.toEquiv r (L q) q.2.1) q.2 := by
    ext ⟨t, p⟩ <;> rfl
  exact h_eq ▸ Measurable.ite h_good (h_fst.prodMk h_snd) measurable_snd

/-- Borel measurability of the time-`t` map `specialFlow P.toEquiv r t : A × ℝ → A × ℝ`. -/
theorem measurable_specialFlow (P : A ≃ᵐ A) {r : A → ℝ} (hr : Measurable r) (t : ℝ) :
    Measurable (specialFlow P.toEquiv r t) :=
  (measurable_specialFlow_uncurry P hr).comp (measurable_const.prodMk measurable_id)
end SpecialFlowMeasurable

/-! ### Measure Preservation and Ergodicity of `specialFlow` -/

section MeasurePreservingAndErgodic

variable {A : Type*} [MeasurableSpace A]

private noncomputable def shearEquiv (P : A ≃ᵐ A) {r : A → ℝ} (hr : Measurable r) (t : ℝ)
    (m : ℤ) : A × ℝ ≃ᵐ A × ℝ where
  toFun p := ((P.toEquiv ^ m) p.1, p.2 + (t - zBirkhoffSum P.toEquiv r m p.1))
  invFun q :=
    ((P.toEquiv ^ (-m)) q.1,
      q.2 - (t - zBirkhoffSum P.toEquiv r m ((P.toEquiv ^ (-m)) q.1)))
  left_inv p := by
    have hz : (P.toEquiv ^ (-m)) ((P.toEquiv ^ m) p.1) = p.1 := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    ext
    · exact hz
    · dsimp only; rw [hz]; ring
  right_inv q := by
    have hz : (P.toEquiv ^ m) ((P.toEquiv ^ (-m)) q.1) = q.1 := by
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
    ext
    · exact hz
    · dsimp only; ring
  measurable_toFun :=
    ((measurable_zpow_apply P m).comp measurable_fst).prodMk
      (measurable_snd.add (measurable_const.sub ((measurable_zBirkhoffSum P hr m).comp
        measurable_fst)))
  measurable_invFun :=
    ((measurable_zpow_apply P (-m)).comp measurable_fst).prodMk
      (measurable_snd.sub (measurable_const.sub ((measurable_zBirkhoffSum P hr m).comp
        ((measurable_zpow_apply P (-m)).comp measurable_fst))))

private lemma measurePreserving_shearEquiv {μ : Measure A} [SigmaFinite μ] (P : A ≃ᵐ A)
    (hP : MeasurePreserving P μ μ) {r : A → ℝ} (hr : Measurable r) (t : ℝ) (m : ℤ) :
    MeasurePreserving (shearEquiv P hr t m) (μ.prod volume) (μ.prod volume) := by
  have hgm : Measurable (Function.uncurry fun a : A ↦ fun s : ℝ ↦
      s + (t - zBirkhoffSum P.toEquiv r m a)) :=
    measurable_snd.add (measurable_const.sub ((measurable_zBirkhoffSum P hr m).comp
      measurable_fst))
  exact (measurePreserving_zpow_apply P hP m).skew_product hgm
    (Eventually.of_forall fun _ ↦ map_add_right_eq_self volume _)

/-- Measure preservation of `specialFlow` on the restricted product
measure
`(μ.prod volume).restrict (specialPhaseSpace r)` for any `SigmaFinite` base measure `μ`,
requiring no uniform lower bound on the measurable roof `r`. -/
theorem measurePreserving_specialFlow_restrict {μ : Measure A} [SigmaFinite μ] (P : A ≃ᵐ A)
    (hP : MeasurePreserving P μ μ) {r : A → ℝ} (hr : Measurable r) (t : ℝ) :
    MeasurePreserving (specialFlow P.toEquiv r t)
      ((μ.prod volume).restrict (specialPhaseSpace r))
      ((μ.prod volume).restrict (specialPhaseSpace r)) := by
  have h_sf : MeasurableSet (specialPhaseSpace r) := measurableSet_specialPhaseSpace hr
  have h_phi : Measurable (specialFlow P.toEquiv r t) := measurable_specialFlow P hr t
  have h_phi_neg : Measurable (specialFlow P.toEquiv r (-t)) := measurable_specialFlow P hr (-t)
  set Ω : Set (A × ℝ) :=
    specialPhaseSpace r ∩ (Prod.fst ⁻¹' nonExplodingBaseSet P.toEquiv r)
  have hΩ : MeasurableSet Ω :=
    h_sf.inter (measurable_fst (measurableSet_nonExplodingBaseSet P hr))
  let U : ℤ → Set (A × ℝ) := fun m ↦
    Ω ∩ {p : A × ℝ | zLapCount P.toEquiv r p.1 (p.2 + t) = m}
  have hU_meas : ∀ m : ℤ, MeasurableSet (U m) := fun m ↦
    hΩ.inter (((measurable_zLapCount P hr).comp
      (measurable_fst.prodMk (measurable_snd.add measurable_const))) (measurableSet_singleton m))
  have hU_disj : Pairwise (fun m₁ m₂ : ℤ ↦ Disjoint (U m₁) (U m₂)) := fun m₁ m₂ hne ↦
    disjoint_left.mpr fun _ hp₁ hp₂ ↦ hne (hp₁.2.symm.trans hp₂.2)
  have h_eq_on_U : ∀ (m : ℤ) {p : A × ℝ}, p ∈ U m →
      specialFlow P.toEquiv r t p = shearEquiv P hr t m p := fun m _ ⟨⟨hp_sf, hp_ne⟩, hp_m⟩ ↦ by
    rw [specialFlow_of_mem t hp_sf hp_ne, hp_m]; exact Prod.ext rfl (by dsimp [shearEquiv]; ring)
  let V : ℤ → Set (A × ℝ) := fun m ↦ specialFlow P.toEquiv r (-t) ⁻¹' U m
  have hV_meas : ∀ m : ℤ, MeasurableSet (V m) := fun m ↦ h_phi_neg (hU_meas m)
  have hV_disj : Pairwise (fun m₁ m₂ : ℤ ↦ Disjoint (V m₁) (V m₂)) := fun m₁ m₂ hne ↦
    (hU_disj hne).preimage _
  have hV_eq_img : ∀ m : ℤ, V m = shearEquiv P hr t m '' U m := fun m ↦ by
    ext q; refine ⟨fun hqV ↦ ⟨specialFlow P.toEquiv r (-t) q, hqV, ?_⟩, ?_⟩
    · rw [← h_eq_on_U m hqV, specialFlow_apply_neg_self]
    · rintro ⟨p, hpU, rfl⟩
      change specialFlow P.toEquiv r (-t) (shearEquiv P hr t m p) ∈ U m
      rwa [← h_eq_on_U m hpU, specialFlow_neg_apply_self]
  refine ⟨h_phi, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply h_phi hE, Measure.restrict_apply (h_phi hE), Measure.restrict_apply hE]
  have h_pre_sf : (specialFlow P.toEquiv r t ⁻¹' E) ∩ specialPhaseSpace r =
      specialFlow P.toEquiv r t ⁻¹' (E ∩ specialPhaseSpace r) := by
    ext p; simp only [mem_inter_iff, mem_preimage, specialFlow_mem_specialPhaseSpace_iff]
  rw [h_pre_sf]
  set E' : Set (A × ℝ) := E ∩ specialPhaseSpace r
  have hE' : MeasurableSet E' := hE.inter h_sf
  have h_split₁ : specialFlow P.toEquiv r t ⁻¹' E' =
      (specialFlow P.toEquiv r t ⁻¹' (E' \ Ω)) ∪ (specialFlow P.toEquiv r t ⁻¹' (E' ∩ Ω)) := by
    rw [← preimage_union, sdiff_union_inter]
  have h_bad_eq : specialFlow P.toEquiv r t ⁻¹' (E' \ Ω) = E' \ Ω := by
    ext p
    by_cases hp : p ∈ Ω
    · have hp_t : specialFlow P.toEquiv r t p ∈ Ω := specialFlow_mem_good_of_mem t hp.1 hp.2
      simp only [mem_preimage, Set.mem_sdiff, hp, hp_t, not_true_eq_false, and_false]
    · have hp_id : specialFlow P.toEquiv r t p = p :=
        specialFlow_of_notMem t (fun h ↦ hp ⟨h.1, h.2⟩)
      simp only [mem_preimage, Set.mem_sdiff, hp_id]
  have h_disj₁ : Disjoint (E' \ Ω) (specialFlow P.toEquiv r t ⁻¹' (E' ∩ Ω)) :=
    disjoint_left.mpr fun p hp₁ hp₂ ↦ hp₁.2 <| by
      have hback := specialFlow_mem_good_of_mem (-t) hp₂.2.1 hp₂.2.2
      rwa [specialFlow_neg_apply_self] at hback
  have h_disj₂ : Disjoint (E' \ Ω) (E' ∩ Ω) :=
    disjoint_sdiff_self_left.mono_right inter_subset_right
  rw [h_split₁, h_bad_eq, measure_union h_disj₁ (h_phi (hE'.inter hΩ))]
  conv_rhs => rw [← sdiff_union_inter E' Ω]
  rw [measure_union h_disj₂ (hE'.inter hΩ)]
  congr 1
  have h_u_union : (specialFlow P.toEquiv r t ⁻¹' (E' ∩ Ω)) =
      ⋃ m : ℤ, ((specialFlow P.toEquiv r t ⁻¹' E') ∩ U m) := by
    ext p
    simp only [mem_preimage, mem_inter_iff, mem_iUnion, U]
    refine ⟨fun ⟨hpE, hpΩ⟩ ↦ ?_,
      fun ⟨_, hpE, hpΩ, _⟩ ↦ ⟨hpE, specialFlow_mem_good_of_mem t hpΩ.1 hpΩ.2⟩⟩
    have hp_orig : p ∈ Ω := by
      have hback := specialFlow_mem_good_of_mem (-t) hpΩ.1 hpΩ.2
      rwa [specialFlow_neg_apply_self] at hback
    exact ⟨zLapCount P.toEquiv r p.1 (p.2 + t), hpE, hp_orig, rfl⟩
  have h_v_union : E' ∩ Ω = ⋃ m : ℤ, (E' ∩ V m) := by
    ext q
    simp only [mem_inter_iff, mem_iUnion, V, mem_preimage, U]
    refine ⟨fun ⟨hqE, hqΩ⟩ ↦ ⟨_, hqE, specialFlow_mem_good_of_mem (-t) hqΩ.1 hqΩ.2, rfl⟩,
      fun ⟨_, hqE, hq_pre, _⟩ ↦ ⟨hqE, ?_⟩⟩
    have hfwd := specialFlow_mem_good_of_mem t hq_pre.1 hq_pre.2
    rwa [specialFlow_apply_neg_self] at hfwd
  rw [h_u_union, h_v_union,
    measure_iUnion (fun m₁ m₂ hne ↦ (hU_disj hne).mono inter_subset_right inter_subset_right)
      (fun m ↦ (h_phi hE').inter (hU_meas m)),
    measure_iUnion (fun m₁ m₂ hne ↦ (hV_disj hne).mono inter_subset_right inter_subset_right)
      (fun m ↦ hE'.inter (hV_meas m))]
  refine tsum_congr fun m ↦ ?_
  have h_piece : (specialFlow P.toEquiv r t ⁻¹' E') ∩ U m =
      shearEquiv P hr t m ⁻¹' (E' ∩ V m) := by
    ext p; rw [hV_eq_img m]
    refine ⟨fun ⟨hpE, hpU⟩ ↦ ⟨by rwa [← h_eq_on_U m hpU], p, hpU, rfl⟩, ?_⟩
    rintro ⟨hp_sh, p', hp'U, hp_eq⟩
    obtain rfl : p' = p := (shearEquiv P hr t m).injective hp_eq
    exact ⟨by rwa [mem_preimage, h_eq_on_U m hp'U], hp'U⟩
  rw [h_piece]
  exact (measurePreserving_shearEquiv P hP hr t m).measure_preimage_equiv (E' ∩ V m)

/-- Measure preservation of `specialFlow` with respect to the normalized
suspension
measure `suspensionMeasure μ r` for every `t : ℝ`. -/
theorem measurePreserving_specialFlow_suspensionMeasure {μ : Measure A} [SigmaFinite μ]
    (P : A ≃ᵐ A) (hP : MeasurePreserving P μ μ) {r : A → ℝ} (hr : Measurable r) (t : ℝ) :
    MeasurePreserving (specialFlow P.toEquiv r t) (suspensionMeasure μ r)
      (suspensionMeasure μ r) := by
  have h_m : Measurable (specialFlow P.toEquiv r t) := measurable_specialFlow P hr t
  by_cases hr_int : Integrable r μ
  · by_cases h_pos : 0 < ∫ a, r a ∂μ
    · rw [suspensionMeasure_of_integrable_pos μ hr_int h_pos]
      exact (measurePreserving_specialFlow_restrict P hP hr t).smul_measure _
    · rw [suspensionMeasure_of_integral_nonpos μ (not_lt.mp h_pos)]
      exact ⟨h_m, Measure.map_zero _⟩
  · rw [suspensionMeasure_of_not_integrable μ hr_int]
    exact ⟨h_m, Measure.map_zero _⟩

/-- Ambrose–Kakutani ergodicity transfer to `(μ.prod volume).restrict (specialPhaseSpace r)` for
a finite measure `μ`, ergodic base automorphism `P : A ≃ᵐ A`, and `μ`-almost everywhere positive
measurable roof `r : A → ℝ` (requiring no uniform lower bound on `r`). -/
theorem isErgodicSemiflow_specialFlow_restrict_of_ae_pos {μ : Measure A} [IsFiniteMeasure μ]
    (P : A ≃ᵐ A) (hP : Ergodic P μ) {r : A → ℝ} (hr : Measurable r)
    (hr_pos : ∀ᵐ a ∂μ, 0 < r a) :
    IsErgodicSemiflow (specialFlow P.toEquiv r)
      ((μ.prod volume).restrict (specialPhaseSpace r)) := by
  have h_sf : MeasurableSet (specialPhaseSpace r) := measurableSet_specialPhaseSpace hr
  have h_ne := ae_mem_nonExplodingBaseSet P hP.toMeasurePreserving hr hr_pos
  rw [isErgodicSemiflow_iff]
  intro E hE h_inv
  let B : Set A := {a : A | (a, (0 : ℝ)) ∈ E}
  have hB : MeasurableSet B := (measurable_id.prodMk measurable_const) hE
  have h_fiber : ∀ {a : A}, a ∈ nonExplodingBaseSet P.toEquiv r →
      ∀ {s : ℝ}, s ∈ Ico 0 (r a) → ((a, s) ∈ E ↔ a ∈ B) := fun {a} ha {s} hs ↦ by
    have hp0 : (a, (0 : ℝ)) ∈ specialPhaseSpace r :=
      (mem_specialPhaseSpace_iff r (a, 0)).mpr ⟨le_rfl, r_pos_of_mem_nonExplodingBaseSet ha⟩
    have h_fl : specialFlow P.toEquiv r s (a, 0) = (a, s) := by
      simpa using specialFlow_eq_add_of_mem_Ico hp0 ha (by simpa using hs)
    have h_eq : (a, (0 : ℝ)) ∈ specialFlow P.toEquiv r s ⁻¹' E ↔ (a, (0 : ℝ)) ∈ E := by
      rw [h_inv s hs.1]
    simpa [mem_preimage, h_fl, B] using h_eq
  have hB_inv : (P ⁻¹' B : Set A) =ᵐ[μ] B := by
    filter_upwards [h_ne] with a ha
    have h_eq : (a, (0 : ℝ)) ∈ specialFlow P.toEquiv r (r a) ⁻¹' E ↔ (a, (0 : ℝ)) ∈ E := by
      rw [h_inv (r a) (r_pos_of_mem_nonExplodingBaseSet ha).le]
    simpa [mem_preimage, specialFlow_roof_apply ha, B] using h_eq
  rcases hP.toPreErgodic.ae_empty_or_univ hB.nullMeasurableSet hB_inv with hB_empty | hB_univ
  · left
    have hES : MeasurableSet (E ∩ specialPhaseSpace r) := hE.inter h_sf
    rw [Measure.restrict_apply hE, Measure.prod_apply hES,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hES)]
    rw [ae_eq_empty] at hB_empty
    filter_upwards [h_ne, measure_eq_zero_iff_ae_notMem.mp hB_empty] with a ha ha_notB
    simp only [Pi.zero_apply, measure_eq_zero_iff_ae_notMem]
    exact Eventually.of_forall fun s ⟨hsE, hs_sf⟩ ↦
      ha_notB ((h_fiber ha ((mem_specialPhaseSpace_iff r (a, s)).mp hs_sf)).mp hsE)
  · right
    have hEcS : MeasurableSet (Eᶜ ∩ specialPhaseSpace r) := hE.compl.inter h_sf
    rw [Measure.restrict_apply hE.compl, Measure.prod_apply hEcS,
      lintegral_eq_zero_iff (measurable_measure_prodMk_left hEcS)]
    have hBc : μ Bᶜ = 0 := by rwa [← ae_eq_univ]
    filter_upwards [h_ne, measure_eq_zero_iff_ae_notMem.mp hBc] with a ha ha_notBc
    simp only [Pi.zero_apply, measure_eq_zero_iff_ae_notMem]
    exact Eventually.of_forall fun s ⟨hsEc, hs_sf⟩ ↦
      hsEc ((h_fiber ha ((mem_specialPhaseSpace_iff r (a, s)).mp hs_sf)).mpr (not_not.mp ha_notBc))

/-- Ambrose–Kakutani ergodicity transfer to `(μ.prod volume).restrict (specialPhaseSpace r)` for
a finite measure `μ`, ergodic base automorphism `P : A ≃ᵐ A`, and everywhere positive measurable
roof `r : A → ℝ`. -/
theorem isErgodicSemiflow_specialFlow_restrict {μ : Measure A} [IsFiniteMeasure μ]
    (P : A ≃ᵐ A) (hP : Ergodic P μ) {r : A → ℝ} (hr : Measurable r) (hr_pos : ∀ a, 0 < r a) :
    IsErgodicSemiflow (specialFlow P.toEquiv r)
      ((μ.prod volume).restrict (specialPhaseSpace r)) :=
  isErgodicSemiflow_specialFlow_restrict_of_ae_pos P hP hr (Eventually.of_forall hr_pos)

/-- Ambrose–Kakutani ergodicity transfer to `suspensionMeasure μ r` for a
finite
measure `μ`, ergodic base automorphism `P : A ≃ᵐ A`, and `μ`-almost everywhere positive measurable
roof `r : A → ℝ`. -/
theorem isErgodicSemiflow_specialFlow_suspensionMeasure_of_ae_pos {μ : Measure A}
    [IsFiniteMeasure μ] (P : A ≃ᵐ A) (hP : Ergodic P μ) {r : A → ℝ} (hr : Measurable r)
    (hr_pos : ∀ᵐ a ∂μ, 0 < r a) :
    IsErgodicSemiflow (specialFlow P.toEquiv r) (suspensionMeasure μ r) := by
  by_cases hr_int : Integrable r μ
  · by_cases h_pos : 0 < ∫ a, r a ∂μ
    · rw [suspensionMeasure_of_integrable_pos μ hr_int h_pos]
      have h_erg := isErgodicSemiflow_specialFlow_restrict_of_ae_pos P hP hr hr_pos
      rw [isErgodicSemiflow_iff] at h_erg ⊢
      intro E hE h_inv
      rcases h_erg hE h_inv with h0 | h0c
      · exact Or.inl (by simp [h0])
      · exact Or.inr (by simp [h0c])
    · rw [suspensionMeasure_of_integral_nonpos μ (not_lt.mp h_pos), isErgodicSemiflow_iff]
      exact fun _ _ _ ↦ Or.inl rfl
  · rw [suspensionMeasure_of_not_integrable μ hr_int, isErgodicSemiflow_iff]
    exact fun _ _ _ ↦ Or.inl rfl

/-- Ambrose–Kakutani ergodicity transfer to `suspensionMeasure μ r` for a
finite
measure `μ`, ergodic base automorphism `P : A ≃ᵐ A`, and everywhere positive measurable roof
`r : A → ℝ`. -/
theorem isErgodicSemiflow_specialFlow_suspensionMeasure {μ : Measure A} [IsFiniteMeasure μ]
    (P : A ≃ᵐ A) (hP : Ergodic P μ) {r : A → ℝ} (hr : Measurable r) (hr_pos : ∀ a, 0 < r a) :
    IsErgodicSemiflow (specialFlow P.toEquiv r) (suspensionMeasure μ r) :=
  isErgodicSemiflow_specialFlow_suspensionMeasure_of_ae_pos P hP hr (Eventually.of_forall hr_pos)
end MeasurePreservingAndErgodic

/-! ### `L²` / Planar Euclidean Phase Space `SpecialPhaseL2` -/

section SpecialPhaseL2

/-- The special flow phase set inside `WithLp 2 (A × ℝ)` under a roof function `r : A → ℝ`:
`{p : WithLp 2 (A × ℝ) | 0 ≤ (WithLp.ofLp p).2 ∧ (WithLp.ofLp p).2 < r (WithLp.ofLp p).1}`. -/
def specialPhaseSetL2 {A : Type*} (r : A → ℝ) : Set (WithLp 2 (A × ℝ)) :=
  {p | 0 ≤ (WithLp.ofLp p).2 ∧ (WithLp.ofLp p).2 < r (WithLp.ofLp p).1}

/-- Definitional unfolding of `specialPhaseSetL2`. -/
theorem specialPhaseSetL2_def {A : Type*} (r : A → ℝ) :
    specialPhaseSetL2 r =
      {p | 0 ≤ (WithLp.ofLp p).2 ∧ (WithLp.ofLp p).2 < r (WithLp.ofLp p).1} :=
  rfl

@[simp, grind =]
theorem mem_specialPhaseSetL2_iff {A : Type*} (r : A → ℝ) (p : WithLp 2 (A × ℝ)) :
    p ∈ specialPhaseSetL2 r ↔
      0 ≤ (WithLp.ofLp p).2 ∧ (WithLp.ofLp p).2 < r (WithLp.ofLp p).1 :=
  Iff.rfl

/-- Membership in `specialPhaseSetL2 r` coincides with `WithLp.ofLp p ∈ specialPhaseSpace r`. -/
theorem mem_specialPhaseSetL2_iff_ofLp {A : Type*} (r : A → ℝ) (p : WithLp 2 (A × ℝ)) :
    p ∈ specialPhaseSetL2 r ↔ WithLp.ofLp p ∈ specialPhaseSpace r := by
  rw [mem_specialPhaseSetL2_iff, mem_specialPhaseSpace_iff]

/-- When `r : A → ℝ` is measurable, `specialPhaseSetL2 r` is measurable in
`WithLp 2 (A × ℝ)`. -/
@[measurability]
theorem measurableSet_specialPhaseSetL2 {A : Type*} [MeasurableSpace A] {r : A → ℝ}
    (hr : Measurable r) : MeasurableSet (specialPhaseSetL2 r) := by
  have h_eq : specialPhaseSetL2 r = WithLp.ofLp ⁻¹' specialPhaseSpace r :=
    Set.ext (mem_specialPhaseSetL2_iff_ofLp r)
  exact h_eq ▸ WithLp.measurable_ofLp 2 (A × ℝ) (measurableSet_specialPhaseSpace hr)

/-- The subtype `↥(specialPhaseSetL2 r)` of `WithLp 2 (A × ℝ)`, endowing the under-graph phase
space with the `L²` / Euclidean product metric when `A` is a metric space. -/
abbrev SpecialPhaseL2 {A : Type*} (r : A → ℝ) := ↥(specialPhaseSetL2 r)

/-- The two-sided special flow `specialFlowL2 P r t : SpecialPhaseL2 r → SpecialPhaseL2 r` on the
`L²` phase space subtype. -/
noncomputable def specialFlowL2 {A : Type*} (P : A ≃ A) (r : A → ℝ) (t : ℝ)
    (x : SpecialPhaseL2 r) : SpecialPhaseL2 r :=
  ⟨WithLp.toLp 2 (specialFlow P r t (WithLp.ofLp x.1)),
    (mem_specialPhaseSetL2_iff_ofLp r _).mpr
      ((specialFlow_mem_specialPhaseSpace_iff P r t (WithLp.ofLp x.1)).mpr
        ((mem_specialPhaseSetL2_iff_ofLp r x.1).mp x.2))⟩

/-- Definitional unfolding of `specialFlowL2`. -/
theorem specialFlowL2_def {A : Type*} (P : A ≃ A) (r : A → ℝ) (t : ℝ) (x : SpecialPhaseL2 r) :
    specialFlowL2 P r t x =
      ⟨WithLp.toLp 2 (specialFlow P r t (WithLp.ofLp x.1)),
        (mem_specialPhaseSetL2_iff_ofLp r _).mpr
          ((specialFlow_mem_specialPhaseSpace_iff P r t (WithLp.ofLp x.1)).mpr
            ((mem_specialPhaseSetL2_iff_ofLp r x.1).mp x.2))⟩ :=
  rfl

@[simp, grind =]
theorem ofLp_coe_specialFlowL2 {A : Type*} (P : A ≃ A) (r : A → ℝ) (t : ℝ)
    (x : SpecialPhaseL2 r) :
    WithLp.ofLp (specialFlowL2 P r t x : WithLp 2 (A × ℝ)) =
      specialFlow P r t (WithLp.ofLp x.1) :=
  rfl

/-- Ambient `WithLp 2 (A × ℝ)` coercion of `specialFlowL2`. -/
theorem coe_specialFlowL2 {A : Type*} (P : A ≃ A) (r : A → ℝ) (t : ℝ) (x : SpecialPhaseL2 r) :
    (specialFlowL2 P r t x : WithLp 2 (A × ℝ)) =
      WithLp.toLp 2 (specialFlow P r t (WithLp.ofLp x.1)) :=
  rfl

@[simp, grind =]
theorem specialFlowL2_zero {A : Type*} (P : A ≃ A) (r : A → ℝ) (x : SpecialPhaseL2 r) :
    specialFlowL2 P r 0 x = x := by
  ext1; rw [WithLp.ext_iff, ofLp_coe_specialFlowL2, specialFlow_zero]

/-- Exact additive `ℝ`-group action law for `specialFlowL2`:
`specialFlowL2 P r (t₁ + t₂) x = specialFlowL2 P r t₂ (specialFlowL2 P r t₁ x)`. -/
theorem specialFlowL2_add {A : Type*} (P : A ≃ A) (r : A → ℝ) (t₁ t₂ : ℝ)
    (x : SpecialPhaseL2 r) :
    specialFlowL2 P r (t₁ + t₂) x = specialFlowL2 P r t₂ (specialFlowL2 P r t₁ x) := by
  ext1
  rw [WithLp.ext_iff, ofLp_coe_specialFlowL2, ofLp_coe_specialFlowL2, ofLp_coe_specialFlowL2,
    specialFlow_add]

@[simp, grind =]
theorem specialFlowL2_neg_apply_self {A : Type*} (P : A ≃ A) (r : A → ℝ) (t : ℝ)
    (x : SpecialPhaseL2 r) :
    specialFlowL2 P r (-t) (specialFlowL2 P r t x) = x := by
  rw [← specialFlowL2_add, add_neg_cancel, specialFlowL2_zero]

@[simp, grind =]
theorem specialFlowL2_apply_neg_self {A : Type*} (P : A ≃ A) (r : A → ℝ) (t : ℝ)
    (x : SpecialPhaseL2 r) :
    specialFlowL2 P r t (specialFlowL2 P r (-t) x) = x := by
  rw [← specialFlowL2_add, neg_add_cancel, specialFlowL2_zero]

/-- Canonical equivalence between `SpecialPhaseL2 r` and `SpecialPhaseSubtype r`. -/
def specialPhaseL2Equiv {A : Type*} (r : A → ℝ) :
    SpecialPhaseL2 r ≃ SpecialPhaseSubtype r where
  toFun x := ⟨WithLp.ofLp x.1, (mem_specialPhaseSetL2_iff_ofLp r x.1).mp x.2⟩
  invFun y := ⟨WithLp.toLp 2 y.1, (mem_specialPhaseSetL2_iff_ofLp r _).mpr y.2⟩
  left_inv x := Subtype.ext (WithLp.toLp_ofLp 2 x.1)
  right_inv _ := Subtype.ext rfl

/-- Canonical measurable equivalence between `SpecialPhaseL2 r` and
`SpecialPhaseSubtype r`. -/
def specialPhaseL2MeasurableEquiv {A : Type*} [MeasurableSpace A] (r : A → ℝ) :
    SpecialPhaseL2 r ≃ᵐ SpecialPhaseSubtype r where
  toEquiv := specialPhaseL2Equiv r
  measurable_toFun :=
    ((WithLp.measurable_ofLp 2 (A × ℝ)).comp measurable_subtype_coe).subtype_mk
  measurable_invFun :=
    ((WithLp.measurable_toLp 2 (A × ℝ)).comp measurable_subtype_coe).subtype_mk

@[simp, grind =]
theorem coe_specialPhaseL2MeasurableEquiv_apply {A : Type*} [MeasurableSpace A] (r : A → ℝ)
    (x : SpecialPhaseL2 r) :
    (specialPhaseL2MeasurableEquiv r x : A × ℝ) = WithLp.ofLp x.1 :=
  rfl

@[simp, grind =]
theorem ofLp_coe_specialPhaseL2MeasurableEquiv_symm_apply {A : Type*} [MeasurableSpace A]
    (r : A → ℝ) (y : SpecialPhaseSubtype r) :
    WithLp.ofLp ((specialPhaseL2MeasurableEquiv r).symm y : WithLp 2 (A × ℝ)) = y.1 :=
  rfl

/-- The normalized suspension measure transferred onto `SpecialPhaseL2 r`
via pullback
along `x ↦ WithLp.ofLp x.1`. -/
noncomputable def specialPhaseL2Measure {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (r : A → ℝ) : Measure (SpecialPhaseL2 r) :=
  (suspensionMeasure μ r).comap (fun x : SpecialPhaseL2 r ↦ WithLp.ofLp x.1)

/-- Definitional unfolding of `specialPhaseL2Measure`. -/
theorem specialPhaseL2Measure_def {A : Type*} [MeasurableSpace A] (μ : Measure A) (r : A → ℝ) :
    specialPhaseL2Measure μ r =
      (suspensionMeasure μ r).comap (fun x : SpecialPhaseL2 r ↦ WithLp.ofLp x.1) :=
  rfl

private lemma measurableEmbedding_ofLp_coe_specialPhaseL2 {A : Type*} [MeasurableSpace A]
    {r : A → ℝ} (hr : Measurable r) :
    MeasurableEmbedding (fun x : SpecialPhaseL2 r ↦ WithLp.ofLp x.1) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_specialPhaseSpace hr)).comp
    (specialPhaseL2MeasurableEquiv r).measurableEmbedding

private lemma range_ofLp_coe_specialPhaseL2 {A : Type*} (r : A → ℝ) :
    Set.range (fun x : SpecialPhaseL2 r ↦ WithLp.ofLp x.1) = specialPhaseSpace r := by
  ext p
  refine ⟨?_, fun hp ↦ ⟨⟨WithLp.toLp 2 p, (mem_specialPhaseSetL2_iff_ofLp r _).mpr hp⟩, rfl⟩⟩
  rintro ⟨x, rfl⟩
  exact (mem_specialPhaseSetL2_iff_ofLp r x.1).mp x.2

private lemma image_ofLp_preimage_specialFlowL2 {A : Type*} (P : A ≃ A) (r : A → ℝ) (t : ℝ)
    (s : Set (SpecialPhaseL2 r)) :
    (fun x : SpecialPhaseL2 r ↦ WithLp.ofLp x.1) '' (specialFlowL2 P r t ⁻¹' s) =
      specialFlow P r t ⁻¹' ((fun x : SpecialPhaseL2 r ↦ WithLp.ofLp x.1) '' s) := by
  have hinj : Function.Injective (fun x : SpecialPhaseL2 r ↦ WithLp.ofLp x.1) :=
    fun _ _ h ↦ Subtype.ext (WithLp.ofLp_injective 2 h)
  ext p
  refine ⟨?_, fun hp ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨specialFlowL2 P r t x, hx, rfl⟩
  · obtain ⟨y, hy, hy_eq⟩ := hp
    have hp_t_sf : specialFlow P r t p ∈ specialPhaseSpace r :=
      hy_eq ▸ (mem_specialPhaseSetL2_iff_ofLp r y.1).mp y.2
    have hp_sf : p ∈ specialPhaseSpace r :=
      (specialFlow_mem_specialPhaseSpace_iff P r t p).mp hp_t_sf
    let x : SpecialPhaseL2 r := ⟨WithLp.toLp 2 p, (mem_specialPhaseSetL2_iff_ofLp r _).mpr hp_sf⟩
    have hxy : specialFlowL2 P r t x = y := hinj hy_eq.symm
    exact ⟨x, by rwa [mem_preimage, hxy], rfl⟩

private lemma suspensionMeasure_univ_lt_top {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (r : A → ℝ) : suspensionMeasure μ r univ < ⊤ := by
  by_cases hr_int : Integrable r μ
  · by_cases h_pos : 0 < ∫ a, r a ∂μ
    · rw [suspensionMeasure_of_integrable_pos μ hr_int h_pos, smul_apply, smul_eq_mul,
        Measure.restrict_apply_univ]
      let r₀ : A → ℝ := hr_int.aestronglyMeasurable.mk r
      have hr₀_meas : Measurable r₀ := hr_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      have hr₀_eq : r =ᵐ[μ] r₀ := hr_int.aestronglyMeasurable.ae_eq_mk
      have hr₀_int : Integrable r₀ μ := hr_int.congr hr₀_eq
      obtain ⟨Z, hZ_sub, _, hZ_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hr₀_eq)
      have h_sub : specialPhaseSpace r ⊆ (Z ×ˢ univ) ∪ specialPhaseSpace r₀ := fun p hp ↦ by
        by_cases hpZ : p.1 ∈ Z
        · exact Or.inl ⟨hpZ, trivial⟩
        · have h_eq_r : r p.1 = r₀ p.1 := not_not.mp fun hne ↦ hpZ (hZ_sub hne)
          obtain ⟨h1, h2⟩ := (mem_specialPhaseSpace_iff r p).mp hp
          exact Or.inr ((mem_specialPhaseSpace_iff r₀ p).mpr ⟨h1, h_eq_r ▸ h2⟩)
      have h_Z_null : (μ.prod volume) (Z ×ˢ (univ : Set ℝ)) = 0 := by
        rw [Measure.prod_prod, hZ_zero, zero_mul]
      have h_r0_fin : (μ.prod volume) (specialPhaseSpace r₀) < ⊤ := by
        rw [prod_volume_specialPhaseSpace μ hr₀_meas]
        refine lt_of_le_of_lt (lintegral_mono fun a ↦ ?_) hr₀_int.2
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self (r₀ a))
      have h_fin : (μ.prod volume) (specialPhaseSpace r) < ⊤ :=
        (measure_mono h_sub).trans_lt <| (measure_union_le _ _).trans_lt <| by
          rw [h_Z_null, zero_add]; exact h_r0_fin
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_fin
    · rw [suspensionMeasure_of_integral_nonpos μ (not_lt.mp h_pos)]; simp
  · rw [suspensionMeasure_of_not_integrable μ hr_int]; simp

/-- `specialPhaseL2Measure μ r` is always a finite measure. -/
noncomputable instance instIsFiniteMeasureSpecialPhaseL2Measure {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (r : A → ℝ) :
    IsFiniteMeasure (specialPhaseL2Measure μ r) where
  measure_univ_lt_top := by
    rw [specialPhaseL2Measure_def]
    exact (Measure.comap_apply_le _ _ MeasurableSet.univ.nullMeasurableSet).trans_lt
      ((measure_mono (subset_univ _)).trans_lt (suspensionMeasure_univ_lt_top μ r))

/-- When `r : A → ℝ` is measurable, nonnegative, and `μ`-integrable with `0 < ∫ a, r a ∂μ`,
`specialPhaseL2Measure μ r` is a probability measure on `SpecialPhaseL2
r`. -/
theorem isProbabilityMeasure_specialPhaseL2Measure {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {r : A → ℝ} (hr : Measurable r) (hr_int : Integrable r μ) (h_pos : 0 < ∫ a, r a ∂μ)
    (hr_nonneg : ∀ a, 0 ≤ r a) :
    IsProbabilityMeasure (specialPhaseL2Measure μ r) := by
  have h_prob : IsProbabilityMeasure (suspensionMeasure μ r) :=
    isProbabilityMeasure_suspensionMeasure μ hr hr_int h_pos hr_nonneg
  have h_emb := measurableEmbedding_ofLp_coe_specialPhaseL2 hr
  constructor
  rw [specialPhaseL2Measure_def, h_emb.comap_apply, image_univ, range_ofLp_coe_specialPhaseL2,
    suspensionMeasure_apply μ hr, inter_self, ← univ_inter (specialPhaseSpace r),
    ← suspensionMeasure_apply μ hr univ, h_prob.measure_univ]

/-- The ambient projection `x ↦ WithLp.ofLp x.1` is measure-preserving from
`specialPhaseL2Measure μ r` to
`suspensionMeasure μ r` when `r` is
measurable. -/
theorem measurePreserving_ofLp_coe_specialPhaseL2 {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {r : A → ℝ} (hr : Measurable r) :
    MeasurePreserving (fun x : SpecialPhaseL2 r ↦ WithLp.ofLp x.1)
      (specialPhaseL2Measure μ r) (suspensionMeasure μ r) := by
  have h_emb := measurableEmbedding_ofLp_coe_specialPhaseL2 hr
  refine ⟨h_emb.measurable, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply h_emb.measurable hE, specialPhaseL2Measure_def, h_emb.comap_apply,
    image_preimage_eq_inter_range, range_ofLp_coe_specialPhaseL2, suspensionMeasure_apply μ hr,
    suspensionMeasure_apply μ hr, inter_assoc, inter_self]

/-- `specialPhaseL2MeasurableEquiv` is measure-preserving between
`specialPhaseL2Measure μ r` and `(suspensionMeasure μ r).comap
Subtype.val`. -/
theorem measurePreserving_specialPhaseL2MeasurableEquiv {A : Type*} [MeasurableSpace A]
    (μ : Measure A) {r : A → ℝ} (hr : Measurable r) :
    MeasurePreserving (specialPhaseL2MeasurableEquiv r)
      (specialPhaseL2Measure μ r) ((suspensionMeasure μ r).comap Subtype.val) := by
  have h_emb_sub : MeasurableEmbedding (Subtype.val : SpecialPhaseSubtype r → A × ℝ) :=
    MeasurableEmbedding.subtype_coe (measurableSet_specialPhaseSpace hr)
  have h_emb_l2 := measurableEmbedding_ofLp_coe_specialPhaseL2 hr
  refine ⟨(specialPhaseL2MeasurableEquiv r).measurable, Measure.ext fun s _ ↦ ?_⟩
  rw [(specialPhaseL2MeasurableEquiv r).map_apply, specialPhaseL2Measure_def, h_emb_l2.comap_apply,
    h_emb_sub.comap_apply]
  congr 1
  ext p
  simp only [mem_image, mem_preimage]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨specialPhaseL2MeasurableEquiv r x, hx, h⟩,
    fun ⟨y, hy, h⟩ ↦ ⟨(specialPhaseL2MeasurableEquiv r).symm y, by simpa using hy, h⟩⟩

/-- Joint Borel measurability of `(t, x) ↦ specialFlowL2 P.toEquiv r t x` on
`ℝ × SpecialPhaseL2 r`. -/
theorem measurable_specialFlowL2_uncurry {A : Type*} [MeasurableSpace A] (P : A ≃ᵐ A)
    {r : A → ℝ} (hr : Measurable r) :
    Measurable (Function.uncurry (specialFlowL2 P.toEquiv r)) :=
  ((WithLp.measurable_toLp 2 (A × ℝ)).comp
    ((measurable_specialFlow_uncurry P hr).comp
      (measurable_fst.prodMk ((WithLp.measurable_ofLp 2 (A × ℝ)).comp
        (measurable_subtype_coe.comp measurable_snd))))).subtype_mk

/-- Borel measurability of `specialFlowL2 P.toEquiv r t : SpecialPhaseL2 r → SpecialPhaseL2 r`. -/
theorem measurable_specialFlowL2 {A : Type*} [MeasurableSpace A] (P : A ≃ᵐ A) {r : A → ℝ}
    (hr : Measurable r) (t : ℝ) :
    Measurable (specialFlowL2 P.toEquiv r t) :=
  (measurable_specialFlowL2_uncurry P hr).comp (measurable_const.prodMk measurable_id)

/-- Measure preservation of `specialFlowL2` with respect to
`specialPhaseL2Measure μ r` for every `t : ℝ`. -/
theorem measurePreserving_specialFlowL2 {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [SigmaFinite μ] (P : A ≃ᵐ A) (hP : MeasurePreserving P μ μ) {r : A → ℝ} (hr : Measurable r)
    (t : ℝ) :
    MeasurePreserving (specialFlowL2 P.toEquiv r t) (specialPhaseL2Measure μ r)
      (specialPhaseL2Measure μ r) := by
  have h_emb := measurableEmbedding_ofLp_coe_specialPhaseL2 hr
  have h_mp := measurePreserving_specialFlow_suspensionMeasure P hP hr t
  have h_m := measurable_specialFlowL2 P hr t
  refine ⟨h_m, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply h_m hs, specialPhaseL2Measure_def, h_emb.comap_apply, h_emb.comap_apply,
    image_ofLp_preimage_specialFlowL2]
  exact h_mp.measure_preimage (h_emb.measurableSet_image.mpr hs).nullMeasurableSet

/-- Ergodicity of `specialFlowL2` with respect to
`specialPhaseL2Measure μ r`
for a finite measure `μ`, ergodic base automorphism `P : A ≃ᵐ A`, and `μ`-almost everywhere
positive measurable roof `r : A → ℝ`. -/
theorem isErgodicSemiflow_specialFlowL2_of_ae_pos {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] (P : A ≃ᵐ A) (hP : Ergodic P μ) {r : A → ℝ} (hr : Measurable r)
    (hr_pos : ∀ᵐ a ∂μ, 0 < r a) :
    IsErgodicSemiflow (specialFlowL2 P.toEquiv r) (specialPhaseL2Measure μ r) := by
  have h_emb := measurableEmbedding_ofLp_coe_specialPhaseL2 hr
  have h_erg := isErgodicSemiflow_specialFlow_suspensionMeasure_of_ae_pos P hP hr hr_pos
  rw [isErgodicSemiflow_iff] at h_erg ⊢
  intro s hs h_inv
  set E : Set (A × ℝ) := (fun x : SpecialPhaseL2 r ↦ WithLp.ofLp x.1) '' s
  have hE : MeasurableSet E := h_emb.measurableSet_image.mpr hs
  have hE_inv : ∀ t : ℝ, 0 ≤ t → specialFlow P.toEquiv r t ⁻¹' E = E := fun t ht ↦ by
    rw [← image_ofLp_preimage_specialFlowL2, h_inv t ht]
  rcases h_erg hE hE_inv with h0 | h0c
  · exact Or.inl (by rw [specialPhaseL2Measure_def, h_emb.comap_apply]; exact h0)
  · right
    rw [specialPhaseL2Measure_def, h_emb.comap_apply]
    refine measure_mono_null (fun p hp ↦ ?_) h0c
    obtain ⟨x, hx_not, rfl⟩ := hp
    rintro ⟨y, hy, hy_eq⟩
    exact hx_not (h_emb.injective hy_eq ▸ hy)

/-- Ergodicity of `specialFlowL2` with respect to
`specialPhaseL2Measure μ r`
for a finite measure `μ`, ergodic base automorphism `P : A ≃ᵐ A`, and everywhere positive
measurable roof `r : A → ℝ`. -/
theorem isErgodicSemiflow_specialFlowL2 {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] (P : A ≃ᵐ A) (hP : Ergodic P μ) {r : A → ℝ} (hr : Measurable r)
    (hr_pos : ∀ a, 0 < r a) :
    IsErgodicSemiflow (specialFlowL2 P.toEquiv r) (specialPhaseL2Measure μ r) :=
  isErgodicSemiflow_specialFlowL2_of_ae_pos P hP hr (Eventually.of_forall hr_pos)

/-- Explicit `L²` / Euclidean distance formula on `SpecialPhaseL2 r` over
any
pseudometric base `A`. -/
theorem dist_specialPhaseL2_eq {A : Type*} [PseudoMetricSpace A] {r : A → ℝ}
    (x y : SpecialPhaseL2 r) :
    dist x y =
      √(dist (WithLp.ofLp x.1).1 (WithLp.ofLp y.1).1 ^ 2 +
        ((WithLp.ofLp x.1).2 - (WithLp.ofLp y.1).2) ^ 2) := by
  change dist x.1 y.1 = _
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [WithLp.prod_dist_eq_add hp2, Real.sqrt_eq_rpow, h2, Real.rpow_two, Real.rpow_two,
    WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_snd, Real.dist_eq, sq_abs]

/-- Planar Euclidean distance `√((a₁ - a₂)² + (b₁ - b₂)²)` on
`SpecialPhaseL2 r` when
the base is a subset `S : Set ℝ` of the real line. -/
theorem dist_specialPhaseL2_realSubtype_eq {S : Set ℝ} {r : ↥S → ℝ} (x y : SpecialPhaseL2 r) :
    dist x y =
      √((((WithLp.ofLp x.1).1 : ℝ) - (WithLp.ofLp y.1).1) ^ 2 +
        ((WithLp.ofLp x.1).2 - (WithLp.ofLp y.1).2) ^ 2) := by
  rw [dist_specialPhaseL2_eq]
  have hd : dist (WithLp.ofLp x.1).1 (WithLp.ofLp y.1).1 =
      |((WithLp.ofLp x.1).1 : ℝ) - (WithLp.ofLp y.1).1| := Real.dist_eq _ _
  rw [hd, sq_abs]

/-- Local Euclidean distance preservation by `specialFlowL2`: for `x :
SpecialPhaseL2 r`
with `(WithLp.ofLp x.1).1 ∈ nonExplodingBaseSet P r` and times `s, t : ℝ` keeping both shifted
heights inside `Ico 0 (r (WithLp.ofLp x.1).1)`,
`dist (specialFlowL2 P r s x) (specialFlowL2 P r t x) = |s - t|`. -/
theorem dist_specialFlowL2_eq_abs_sub {A : Type*} [PseudoMetricSpace A] (P : A ≃ A) (r : A → ℝ)
    {x : SpecialPhaseL2 r} (ha : (WithLp.ofLp x.1).1 ∈ nonExplodingBaseSet P r) {s t : ℝ}
    (hs : (WithLp.ofLp x.1).2 + s ∈ Ico 0 (r (WithLp.ofLp x.1).1))
    (ht : (WithLp.ofLp x.1).2 + t ∈ Ico 0 (r (WithLp.ofLp x.1).1)) :
    dist (specialFlowL2 P r s x) (specialFlowL2 P r t x) = |s - t| := by
  have hp : WithLp.ofLp x.1 ∈ specialPhaseSpace r :=
    (mem_specialPhaseSetL2_iff_ofLp r x.1).mp x.2
  rw [dist_specialPhaseL2_eq, ofLp_coe_specialFlowL2, ofLp_coe_specialFlowL2,
    specialFlow_eq_add_of_mem_Ico hp ha hs, specialFlow_eq_add_of_mem_Ico hp ha ht]
  dsimp only
  have hsub : (WithLp.ofLp x.1).2 + s - ((WithLp.ofLp x.1).2 + t) = s - t := by ring
  rw [dist_self, sq, mul_zero, zero_add, hsub, Real.sqrt_sq_eq_abs]

/-- Around every interior fiber point `x : SpecialPhaseL2 r` with
`(WithLp.ofLp x.1).1 ∈ nonExplodingBaseSet P r` and `0 < (WithLp.ofLp x.1).2`, there exists
`δ > 0` such that `specialFlowL2 P r` is an exact Euclidean isometry on `Ioo (-δ) δ`. -/
theorem exists_pos_forall_dist_specialFlowL2_eq {A : Type*} [PseudoMetricSpace A] (P : A ≃ A)
    (r : A → ℝ) {x : SpecialPhaseL2 r} (ha : (WithLp.ofLp x.1).1 ∈ nonExplodingBaseSet P r)
    (hb : 0 < (WithLp.ofLp x.1).2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃s t : ℝ⦄, s ∈ Ioo (-δ) δ → t ∈ Ioo (-δ) δ →
      dist (specialFlowL2 P r s x) (specialFlowL2 P r t x) = |s - t| := by
  set a := (WithLp.ofLp x.1).1
  set b := (WithLp.ofLp x.1).2
  set δ := min b (r a - b)
  have hlt : b < r a := x.2.2
  refine ⟨δ, lt_min hb (sub_pos.mpr hlt), fun s t hs ht ↦ ?_⟩
  have h_in : ∀ {u : ℝ}, u ∈ Ioo (-δ) δ → b + u ∈ Ico 0 (r a) := fun ⟨hu₁, hu₂⟩ ↦ by
    have h₁ : δ ≤ b := min_le_left b (r a - b)
    have h₂ : δ ≤ r a - b := min_le_right b (r a - b)
    exact ⟨by linarith, by linarith⟩
  exact dist_specialFlowL2_eq_abs_sub P r ha (h_in hs) (h_in ht)
end SpecialPhaseL2
end Papers.arxiv_2411_13486
