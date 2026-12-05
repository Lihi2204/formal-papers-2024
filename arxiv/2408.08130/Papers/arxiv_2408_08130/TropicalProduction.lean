module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, Stéphane Mussard, Paola
   Ravelojaona, "Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production
   Technologies", arXiv:2408.08130, https://arxiv.org/abs/2408.08130. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08130.QuantizedModels

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Tropical.BigOperators
import Mathlib.Algebra.Tropical.Lattice
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-!
# Spans, Tropical Canonical Hulls, and Tropical Production Models

Formalization of Section 5.1 (spans, tropical canonical hulls, tropical VRS/CRS production
technologies, and Shephard axioms) of Walter Briec, Stéphane Mussard, and Paola Ravelojaona,
*Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production Technologies*
(`arXiv:2408.08130`, CC BY 4.0), in Lean under standard Lean axioms.

## Main declarations

- `homogHull`, `posHomogHull`, `nonnegHomogHull`, `transHomogHull`, `expVec_transHomogHull_eq`:
  homogeneous, positive/nonnegative homogeneous, and translation-homothetic spans.
- `tropCanonicalHullMax`, `tropCanonicalHullMin`, `alphaCanonicalHull`, and the span identities
  linking $Cc^{\sigma_\alpha}(A)$, $Cc^{\sigma_\infty}(A)$, and $Cc^{\sigma_{-\infty}}(A)$ to
  $Th(A)$ and $Cc^\alpha(\mathbf{e}^A)$.
- `tropVRSTechMax`, `tropCRSTechMax`, `tropVRSTechMin`, `tropCRSTechMin`, untruncated hull sets
  `tropVRSHullMax`/`Min` and `tropCRSHullMax`/`Min`, product hulls `tropProdConvexHullMax`/`Min`
  and `tropProdCanonicalHullMax`/`Min`, Shephard axioms T1–T3 (`IsProductionTech`), T4
  (`IsGraphTransHomothetic`), and tropical convexity.

## Source correspondence

- §5.1 (spans & canonical hulls): `homogHull`, `posHomogHull`, `nonnegHomogHull`,
  `transHomogHull`, `expVec_transHomogHull_eq`, `tropCanonicalHullMax`/`Min`,
  `alphaCanonicalHull`, `quantizedCanonicalHull_eq_log_alphaCanonicalHull_exp`,
  `quantizedCanonicalHull_eq_sUnion_sigma_transHomogHull`,
  `tropCanonicalHullMax_eq_sUnion_maxPlus_transHomogHull`,
  `tropCanonicalHullMin_eq_sUnion_minPlus_transHomogHull`.
- §5.1 (tropical technologies & axioms): `tropVRSTechMax`, `tropCRSTechMax`, `tropVRSTechMin`,
  `tropCRSTechMin`, `isClosedTech_*`, `isBoundedTech_*`, `isStronglyDisposable_*`,
  `isProductionTech_*`, `isGraphTransHomothetic_*`, `isMaxPlusConvex_*`, `isMinPlusConvex_*`.

## Formalization notes

- §5.1 writes $Cc^{\sigma_\alpha}(A) = Co^{\sigma_\alpha}(Hh(A))$ with the multiplicative span
  $Hh(A)$ instead of the additive translation-homothetic span $Th(A)$, and writes
  $\mathbf{exp}(Th(A)) = Hh(\mathbf{exp}(A))$ where $\lambda > 0$ (`posHomogHull`) holds.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2408_08130

private lemma expVec_apply_local {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    expVec x i = Real.exp (x i) := rfl
private lemma logVec_apply_local {d : ℕ} (y : Fin d → ℝ) (i : Fin d) :
    logVec y i = Real.log (y i) := rfl
private lemma expMat_apply_local {l d : ℕ} (A : Fin l → Fin d → ℝ) (k : Fin l) (i : Fin d) :
    expMat A k i = Real.exp (A k i) := rfl
private lemma mem_sigmaConvexHull_local {l d : ℕ} {α : ℝ} {A : Fin l → Fin d → ℝ}
    {x : Fin d → ℝ} : x ∈ sigmaConvexHull α A ↔ ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧
      (∑ k, t k = 1) ∧ ∀ i, x i = (1 / α) * Real.log (∑ k, t k * Real.exp (α * A k i)) := Iff.rfl
private lemma mem_maxPlusConvexHull_local {l d : ℕ} {A : Fin l → Fin d → ℝ} {x : Fin d → ℝ} :
    x ∈ maxPlusConvexHull A ↔ ∃ t : Fin l → WithBot ℝ, (⨆ k, t k = (0 : WithBot ℝ)) ∧
      ∀ i, (x i : WithBot ℝ) = ⨆ k, t k + (A k i : WithBot ℝ) := Iff.rfl
private lemma mem_minPlusConvexHull_local {l d : ℕ} {A : Fin l → Fin d → ℝ} {x : Fin d → ℝ} :
    x ∈ minPlusConvexHull A ↔ ∃ t : Fin l → WithTop ℝ, (⨅ k, t k = (0 : WithTop ℝ)) ∧
      ∀ i, (x i : WithTop ℝ) = ⨅ k, t k + (A k i : WithTop ℝ) := Iff.rfl
private lemma prodJoinHomeo_apply_local (m n : ℕ) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    (prodJoinHomeo m n p : Fin (m + n) → ℝ) = Fin.append p.1 p.2 := rfl

/-! ### Part 1: Spans, Canonical Tropical Hulls, and Models (§5.1) -/

section SpansAndCanonicalHulls

/-- Homogeneous span $Hh(C) = \{\lambda v : v \in C, \lambda \in \mathbb{R}\}$. -/
def homogHull {d : ℕ} (C : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∃ v ∈ C, ∃ lam : ℝ, x = lam • v}
theorem homogHull_def {d : ℕ} (C : Set (Fin d → ℝ)) :
    homogHull C = {x | ∃ v ∈ C, ∃ lam : ℝ, x = lam • v} := rfl
@[simp, grind =] theorem mem_homogHull_iff {d : ℕ} {C : Set (Fin d → ℝ)} {x : Fin d → ℝ} :
    x ∈ homogHull C ↔ ∃ v ∈ C, ∃ lam : ℝ, x = lam • v := Iff.rfl
/-- Positive homogeneous span $\{\lambda v : v \in C, \lambda > 0\}$. -/
def posHomogHull {d : ℕ} (C : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∃ v ∈ C, ∃ lam : ℝ, 0 < lam ∧ x = lam • v}
theorem posHomogHull_def {d : ℕ} (C : Set (Fin d → ℝ)) :
    posHomogHull C = {x | ∃ v ∈ C, ∃ lam : ℝ, 0 < lam ∧ x = lam • v} := rfl
@[simp, grind =] theorem mem_posHomogHull_iff {d : ℕ} {C : Set (Fin d → ℝ)} {x : Fin d → ℝ} :
    x ∈ posHomogHull C ↔ ∃ v ∈ C, ∃ lam : ℝ, 0 < lam ∧ x = lam • v := Iff.rfl
/-- Nonnegative homogeneous span $\{\lambda v : v \in C, \lambda \ge 0\}$. -/
def nonnegHomogHull {d : ℕ} (C : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∃ v ∈ C, ∃ lam : ℝ, 0 ≤ lam ∧ x = lam • v}
theorem nonnegHomogHull_def {d : ℕ} (C : Set (Fin d → ℝ)) :
    nonnegHomogHull C = {x | ∃ v ∈ C, ∃ lam : ℝ, 0 ≤ lam ∧ x = lam • v} := rfl
@[simp, grind =] theorem mem_nonnegHomogHull_iff {d : ℕ} {C : Set (Fin d → ℝ)} {x : Fin d → ℝ} :
    x ∈ nonnegHomogHull C ↔ ∃ v ∈ C, ∃ lam : ℝ, 0 ≤ lam ∧ x = lam • v := Iff.rfl
/-- Translation-homothetic span $Th(C) = \{v + \delta \mathbf{1}_d : v \in C, \delta \in
\mathbb{R}\}$. -/
def transHomogHull {d : ℕ} (C : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {x | ∃ v ∈ C, ∃ delta : ℝ, x = fun i ↦ v i + delta}
theorem transHomogHull_def {d : ℕ} (C : Set (Fin d → ℝ)) :
    transHomogHull C = {x | ∃ v ∈ C, ∃ delta : ℝ, x = fun i ↦ v i + delta} := rfl
@[simp, grind =] theorem mem_transHomogHull_iff {d : ℕ} {C : Set (Fin d → ℝ)} {x : Fin d → ℝ} :
    x ∈ transHomogHull C ↔ ∃ v ∈ C, ∃ delta : ℝ, x = fun i ↦ v i + delta := Iff.rfl

/-- Exponential image of $Th(C)$ equals the positive homogeneous span of $\mathbf{exp}(C)$. -/
theorem expVec_transHomogHull_eq {d : ℕ} (C : Set (Fin d → ℝ)) :
    expVec '' transHomogHull C = posHomogHull (expVec '' C) := by
  ext y; simp only [Set.mem_image, mem_transHomogHull_iff, mem_posHomogHull_iff]; constructor
  · rintro ⟨_, ⟨v, hv, delta, rfl⟩, rfl⟩
    exact ⟨expVec v, ⟨v, hv, rfl⟩, Real.exp delta, Real.exp_pos delta, funext fun i ↦ by
      simp [expVec_apply_local, Real.exp_add, mul_comm]⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, lam, hlam, rfl⟩
    exact ⟨fun i ↦ v i + Real.log lam, ⟨v, hv, Real.log lam, rfl⟩, funext fun i ↦ by
      simp [expVec_apply_local, Real.exp_add, Real.exp_log hlam, mul_comm]⟩

/-- Max-Plus canonical hull $Cc^{\sigma_\infty}(A)$ over $\mathbb{M}_\infty =
\mathbb{R} \cup \{-\infty\}$. -/
def tropCanonicalHullMax {l d : ℕ} (A : Fin l → Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | ∃ t : Fin l → WithBot ℝ, (∃ k, t k ≠ ⊥) ∧
    ∀ i, (x i : WithBot ℝ) = ⨆ k, t k + (A k i : WithBot ℝ)}
theorem tropCanonicalHullMax_def {l d : ℕ} (A : Fin l → Fin d → ℝ) :
    tropCanonicalHullMax A = {x | ∃ t : Fin l → WithBot ℝ, (∃ k, t k ≠ ⊥) ∧
      ∀ i, (x i : WithBot ℝ) = ⨆ k, t k + (A k i : WithBot ℝ)} := rfl
@[simp, grind =] theorem mem_tropCanonicalHullMax_iff {l d : ℕ} {A : Fin l → Fin d → ℝ}
    {x : Fin d → ℝ} : x ∈ tropCanonicalHullMax A ↔ ∃ t : Fin l → WithBot ℝ, (∃ k, t k ≠ ⊥) ∧
      ∀ i, (x i : WithBot ℝ) = ⨆ k, t k + (A k i : WithBot ℝ) := Iff.rfl
theorem mem_tropCanonicalHullMax_iff_maxTropical {l d : ℕ} (A : Fin l → Fin d → ℝ)
    {x : Fin d → ℝ} : x ∈ tropCanonicalHullMax A ↔ ∃ w : Fin l → MaxTropical (WithBot ℝ),
      (∃ k, w k ≠ 0) ∧ ∀ i, MaxTropical.trop (x i : WithBot ℝ) =
        ∑ k, w k * MaxTropical.trop (A k i : WithBot ℝ) :=
  ⟨fun ⟨t, ⟨k, hk⟩, hxi⟩ ↦ ⟨fun j ↦ MaxTropical.trop (t j),
    ⟨k, fun h ↦ hk (congrArg MaxTropical.untrop h)⟩,
    fun i ↦ MaxTropical.untrop_injective (by rw [MaxTropical.untrop_sum]; simpa using hxi i)⟩,
   fun ⟨w, ⟨k, hk⟩, hxi⟩ ↦ ⟨fun j ↦ MaxTropical.untrop (w j),
    ⟨k, fun h ↦ hk (MaxTropical.untrop_injective (by simpa using h))⟩,
    fun i ↦ by simpa [MaxTropical.untrop_sum] using congrArg MaxTropical.untrop (hxi i)⟩⟩

/-- Min-Plus canonical hull $Cc^{\sigma_{-\infty}}(A)$ over $\mathbb{M}_{-\infty} =
\mathbb{R} \cup \{+\infty\}$. -/
def tropCanonicalHullMin {l d : ℕ} (A : Fin l → Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | ∃ t : Fin l → WithTop ℝ, (∃ k, t k ≠ ⊤) ∧
    ∀ i, (x i : WithTop ℝ) = ⨅ k, t k + (A k i : WithTop ℝ)}
theorem tropCanonicalHullMin_def {l d : ℕ} (A : Fin l → Fin d → ℝ) :
    tropCanonicalHullMin A = {x | ∃ t : Fin l → WithTop ℝ, (∃ k, t k ≠ ⊤) ∧
      ∀ i, (x i : WithTop ℝ) = ⨅ k, t k + (A k i : WithTop ℝ)} := rfl
@[simp, grind =] theorem mem_tropCanonicalHullMin_iff {l d : ℕ} {A : Fin l → Fin d → ℝ}
    {x : Fin d → ℝ} : x ∈ tropCanonicalHullMin A ↔ ∃ t : Fin l → WithTop ℝ, (∃ k, t k ≠ ⊤) ∧
      ∀ i, (x i : WithTop ℝ) = ⨅ k, t k + (A k i : WithTop ℝ) := Iff.rfl
theorem mem_tropCanonicalHullMin_iff_minTropical {l d : ℕ} (A : Fin l → Fin d → ℝ)
    {x : Fin d → ℝ} : x ∈ tropCanonicalHullMin A ↔ ∃ w : Fin l → MinTropical (WithTop ℝ),
      (∃ k, w k ≠ 0) ∧ ∀ i, MinTropical.trop (x i : WithTop ℝ) =
        ∑ k, w k * MinTropical.trop (A k i : WithTop ℝ) :=
  ⟨fun ⟨t, ⟨k, hk⟩, hxi⟩ ↦ ⟨fun j ↦ MinTropical.trop (t j),
    ⟨k, fun h ↦ hk (congrArg MinTropical.untrop h)⟩,
    fun i ↦ MinTropical.untrop_injective (by rw [MinTropical.untrop_sum]; simpa using hxi i)⟩,
   fun ⟨w, ⟨k, hk⟩, hxi⟩ ↦ ⟨fun j ↦ MinTropical.untrop (w j),
    ⟨k, fun h ↦ hk (MinTropical.untrop_injective (by simpa using h))⟩,
    fun i ↦ by simpa [MinTropical.untrop_sum] using congrArg MinTropical.untrop (hxi i)⟩⟩

/-- Positive-$\alpha$ canonical power-mean hull $Cc^\alpha(A)$. -/
noncomputable def alphaCanonicalHull {l d : ℕ} (α : ℝ) (A : Fin l → Fin d → ℝ) :
    Set (Fin d → ℝ) := {x | ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧ (∃ k, 0 < t k) ∧
      ∀ i, x i = powerIso (1 / α) (∑ k, powerIso α (t k * A k i))}
theorem alphaCanonicalHull_def {l d : ℕ} (α : ℝ) (A : Fin l → Fin d → ℝ) :
    alphaCanonicalHull α A = {x | ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧ (∃ k, 0 < t k) ∧
      ∀ i, x i = powerIso (1 / α) (∑ k, powerIso α (t k * A k i))} := rfl
@[simp, grind =] theorem mem_alphaCanonicalHull_iff {l d : ℕ} {α : ℝ} {A : Fin l → Fin d → ℝ}
    {x : Fin d → ℝ} : x ∈ alphaCanonicalHull α A ↔ ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧
      (∃ k, 0 < t k) ∧ ∀ i, x i = powerIso (1 / α) (∑ k, powerIso α (t k * A k i)) := Iff.rfl

/-- For $\alpha > 0$, $Cc^\alpha(A)$ coincides with the positive homogeneous span of
$Co^{\phi_\alpha}(A)$. -/
theorem alphaCanonicalHull_eq_posHomogHull_phiConvexHull {l d : ℕ} {α : ℝ} (hα : 0 < α)
    (A : Fin l → Fin d → ℝ) : alphaCanonicalHull α A = posHomogHull (phiConvexHull α A) := by
  ext y; constructor
  · rintro ⟨t, ht0, ⟨k₀, hk₀⟩, hy⟩
    let S : ℝ := ∑ k, (t k) ^ α
    have hS : 0 < S := lt_of_lt_of_le (Real.rpow_pos_of_pos hk₀ α)
      (Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg (ht0 k) _) (Finset.mem_univ k₀))
    let lam : ℝ := S ^ (1 / α)
    have hlam : 0 < lam := Real.rpow_pos_of_pos hS _
    have hlam_pow : lam ^ α = S := by
      rw [← Real.rpow_mul hS.le, one_div_mul_cancel hα.ne', Real.rpow_one]
    let u : Fin l → ℝ := fun k ↦ t k / lam
    refine ⟨fun i ↦ powerIso (1 / α) (∑ k, powerIso α (u k * A k i)),
      ⟨u, fun k ↦ div_nonneg (ht0 k) hlam.le, by
        simp_rw [u, Real.div_rpow (ht0 _) hlam.le, hlam_pow, div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hS.ne', fun _ ↦ rfl⟩, lam, hlam, funext fun i ↦ ?_⟩
    have hsum : ∑ k, powerIso α (t k * A k i) =
        powerIso α lam * ∑ k, powerIso α (u k * A k i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← powerIso_mul hα.ne', show lam * (u k * A k i) = t k * A k i by
        dsimp only [u]; field_simp [hlam.ne']]
    rw [hy i, Pi.smul_apply, smul_eq_mul, hsum, powerIso_mul (one_div_pos.mpr hα).ne',
      powerIso_inv_cancel hα]
  · rintro ⟨z, ⟨u, hu0, hu1, hz⟩, lam, hlam, rfl⟩
    have hupos : ∃ k, 0 < u k := by
      by_contra hne; push Not at hne
      have : ∑ k, (u k) ^ α = 0 := Finset.sum_eq_zero fun k _ ↦ by
        rw [le_antisymm (hne k) (hu0 k), Real.zero_rpow hα.ne']
      linarith
    obtain ⟨k₀, hk₀⟩ := hupos
    refine ⟨fun k ↦ lam * u k, fun k ↦ mul_nonneg hlam.le (hu0 k), ⟨k₀, mul_pos hlam hk₀⟩,
      fun i ↦ ?_⟩
    have hsum : ∑ k, powerIso α (lam * u k * A k i) =
        powerIso α lam * ∑ k, powerIso α (u k * A k i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, powerIso_mul hα.ne']
    rw [Pi.smul_apply, smul_eq_mul, hz i, hsum, powerIso_mul (one_div_pos.mpr hα).ne',
      powerIso_inv_cancel hα]

/-- For $\alpha > 0$, $Cc^{\sigma_\alpha}(A) = \mathbf{ln}(Cc^\alpha(\mathbf{e}^A))$. -/
theorem quantizedCanonicalHull_eq_log_alphaCanonicalHull_exp {l d : ℕ} {α : ℝ} (hα : 0 < α)
    (A : Fin l → Fin d → ℝ) :
    quantizedCanonicalHull α A = logVec '' alphaCanonicalHull α (expMat A) := by
  ext x; constructor
  · rintro ⟨s, hs0, ⟨k₀, hk₀⟩, hxi⟩
    refine ⟨expVec x, ⟨fun k ↦ (s k) ^ (1 / α), fun k ↦ Real.rpow_nonneg (hs0 k) _,
      ⟨k₀, Real.rpow_pos_of_pos hk₀ _⟩, fun i ↦ ?_⟩, logVec_expVec x⟩
    have hpow : ∀ k, powerIso α ((s k) ^ (1 / α) * expMat A k i) =
        s k * Real.exp (α * A k i) := fun k ↦ by
      rw [expMat_apply_local, powerIso_nonneg (mul_nonneg (Real.rpow_nonneg (hs0 k) _)
          (Real.exp_pos _).le), Real.mul_rpow (Real.rpow_nonneg (hs0 k) _) (Real.exp_pos _).le,
        ← Real.rpow_mul (hs0 k), one_div_mul_cancel hα.ne', Real.rpow_one,
        ← Real.exp_mul, mul_comm (A k i) α]
    simp_rw [hpow]
    have hS := sum_mul_exp_pos hs0 ⟨k₀, hk₀⟩ (fun k ↦ α * A k i)
    rw [powerIso_nonneg hS.le, expVec_apply_local, hxi i, Real.rpow_def_of_pos hS, mul_comm]
  · rintro ⟨y, ⟨t, ht0, ⟨k₀, hk₀⟩, hyi⟩, rfl⟩
    have hs0 : ∀ k, 0 ≤ (t k) ^ α := fun k ↦ Real.rpow_nonneg (ht0 k) _
    have hk₀' : 0 < (t k₀) ^ α := Real.rpow_pos_of_pos hk₀ _
    refine ⟨fun k ↦ (t k) ^ α, hs0, ⟨k₀, hk₀'⟩, fun i ↦ ?_⟩
    have hpow : ∀ k, powerIso α (t k * expMat A k i) = (t k) ^ α * Real.exp (α * A k i) :=
      fun k ↦ by
        rw [expMat_apply_local, powerIso_nonneg (mul_nonneg (ht0 k) (Real.exp_pos _).le),
          Real.mul_rpow (ht0 k) (Real.exp_pos _).le, ← Real.exp_mul, mul_comm (A k i) α]
    have hy_eq : y i = (∑ k, (t k) ^ α * Real.exp (α * A k i)) ^ (1 / α) := by
      rw [hyi i]; simp_rw [hpow]
      exact powerIso_nonneg (sum_mul_exp_pos hs0 ⟨k₀, hk₀'⟩ (fun k ↦ α * A k i)).le
    rw [logVec_apply_local, hy_eq, Real.log_rpow (sum_mul_exp_pos hs0 ⟨k₀, hk₀'⟩ _)]

/-- For $l \ge 1$ and $\alpha \in \mathbb{R}$, $Cc^{\sigma_\alpha}(A)$ equals the union of
$Co^{\sigma_\alpha}(A + \delta \mathbf{1})$ over $\delta \in \mathbb{R}$. -/
theorem quantizedCanonicalHull_eq_iUnion_sigmaConvexHull_add {l d : ℕ} (hl : 0 < l) (α : ℝ)
    (A : Fin l → Fin d → ℝ) :
    quantizedCanonicalHull α A = ⋃ delta : ℝ, sigmaConvexHull α (fun k i ↦ A k i + delta) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  ext x; simp only [mem_quantizedCanonicalHull_iff, Set.mem_iUnion, mem_sigmaConvexHull_local]
  constructor
  · rintro ⟨s, hs0, ⟨k₀, hk₀⟩, hxi⟩; by_cases hα : α = 0
    · exact ⟨0, fun k ↦ if k = k₀ then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
        by simp, fun i ↦ by simpa [hα] using hxi i⟩
    · let S : ℝ := ∑ k, s k
      have hS : 0 < S := lt_of_lt_of_le hk₀
        (Finset.single_le_sum (fun k _ ↦ hs0 k) (Finset.mem_univ k₀))
      refine ⟨(1 / α) * Real.log S, fun k ↦ s k / S, fun k ↦ div_nonneg (hs0 k) hS.le,
        by simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hS.ne', fun i ↦ ?_⟩
      have hsum : ∑ k, (s k / S) * Real.exp (α * (A k i + (1 / α) * Real.log S)) =
          ∑ k, s k * Real.exp (α * A k i) := Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_add, ← mul_assoc, mul_one_div_cancel hα, one_mul, Real.exp_add, Real.exp_log hS]
        field_simp [hS.ne']
      rw [hsum, hxi i]
  · rintro ⟨delta, t, ht0, ht1, hxi⟩; obtain ⟨k₀, hk₀⟩ := exists_pos_of_sum_eq_one ht0 ht1
    refine ⟨fun k ↦ t k * Real.exp (α * delta), fun k ↦ mul_nonneg (ht0 k) (Real.exp_pos _).le,
      ⟨k₀, mul_pos hk₀ (Real.exp_pos _)⟩, fun i ↦ ?_⟩
    have hsum : ∑ k, (t k * Real.exp (α * delta)) * Real.exp (α * A k i) =
        ∑ k, t k * Real.exp (α * (A k i + delta)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [mul_add, Real.exp_add]; ring
    rw [hsum, hxi i]

/-- $Cc^{\sigma_\alpha}(A)$ is generated by $Co^{\sigma_\alpha}$ over finite subsets of
$Th(A)$ (repairing the homogeneous-span slip $Hh(A)$ to $Th(A)$). -/
theorem quantizedCanonicalHull_eq_sUnion_sigma_transHomogHull {l d : ℕ} (α : ℝ)
    (A : Fin l → Fin d → ℝ) :
    quantizedCanonicalHull α A = {x | ∃ m : ℕ, ∃ F : Fin m → Fin d → ℝ,
      0 < m ∧ (∀ r, F r ∈ transHomogHull (Set.range A)) ∧ x ∈ sigmaConvexHull α F} := by
  classical
  ext x; constructor
  · intro hx; rcases Nat.eq_zero_or_pos l with rfl | hl
    · rcases hx with ⟨_, _, ⟨k, _⟩, _⟩; exact Fin.elim0 k
    · rw [quantizedCanonicalHull_eq_iUnion_sigmaConvexHull_add hl] at hx
      obtain ⟨delta, hxd⟩ := Set.mem_iUnion.mp hx
      exact ⟨l, fun k i ↦ A k i + delta, hl, fun k ↦ ⟨A k, ⟨k, rfl⟩, delta, rfl⟩, hxd⟩
  · rintro ⟨m, F, hm, hF, t, ht0, ht1, hxi⟩; obtain ⟨_, ⟨k₀, rfl⟩, _, _⟩ := hF ⟨0, hm⟩
    choose v hv delta hF_eq using hF; choose idx hidx using hv; by_cases hα : α = 0
    · exact ⟨fun k ↦ if k = k₀ then 1 else 0, fun k ↦ by dsimp only; split_ifs <;> norm_num,
        ⟨k₀, by simp⟩, fun i ↦ by simpa [hα] using hxi i⟩
    · let s : Fin l → ℝ := fun k ↦
        ∑ r ∈ Finset.univ.filter (fun r ↦ idx r = k), t r * Real.exp (α * delta r)
      obtain ⟨r₀, hr₀⟩ := exists_pos_of_sum_eq_one ht0 ht1
      refine ⟨s, fun k ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (ht0 r) (Real.exp_pos _).le,
        ⟨idx r₀, lt_of_lt_of_le (mul_pos hr₀ (Real.exp_pos _)) (Finset.single_le_sum (fun r _ ↦
          mul_nonneg (ht0 r) (Real.exp_pos _).le) (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀,
            rfl⟩))⟩, fun i ↦ ?_⟩
      have hsum : ∑ k : Fin l, s k * Real.exp (α * A k i) =
          ∑ r : Fin m, t r * Real.exp (α * F r i) := calc
        ∑ k : Fin l, s k * Real.exp (α * A k i)
            = ∑ k : Fin l, ∑ r ∈ Finset.univ.filter (fun r ↦ idx r = k),
                t r * Real.exp (α * delta r) * Real.exp (α * A (idx r) i) :=
              Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).trans
                (Finset.sum_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2])
        _ = ∑ r : Fin m, t r * Real.exp (α * delta r) * Real.exp (α * A (idx r) i) :=
              Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        _ = ∑ r : Fin m, t r * Real.exp (α * F r i) := Finset.sum_congr rfl fun r _ ↦ by
              rw [congrFun (hF_eq r) i, ← hidx r, mul_add, Real.exp_add]; ring
      rw [hsum, hxi i]

/-- For $l \ge 1$, $Cc^{\sigma_\infty}(A)$ equals the union of $Co^{\sigma_\infty}(A + \delta
\mathbf{1})$ over $\delta \in \mathbb{R}$. -/
theorem tropCanonicalHullMax_eq_iUnion_maxPlus_add {l d : ℕ} (hl : 0 < l)
    (A : Fin l → Fin d → ℝ) :
    tropCanonicalHullMax A = ⋃ delta : ℝ, maxPlusConvexHull (fun k i ↦ A k i + delta) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  ext x; simp only [mem_tropCanonicalHullMax_iff, Set.mem_iUnion, mem_maxPlusConvexHull_local]
  constructor
  · rintro ⟨t, ⟨k₁, hk₁⟩, hxi⟩; obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := t)
    have hne : t k₀ ≠ ⊥ := fun hb ↦
      hk₁ (le_antisymm ((hb ▸ hk₀ ▸ le_ciSup (Set.finite_range t).bddAbove k₁)) bot_le)
    lift t k₀ to ℝ using hne with delta hdelta
    let s : Fin l → WithBot ℝ := fun k ↦
      match t k with | ⊥ => ⊥ | (r : ℝ) => ((r - delta : ℝ) : WithBot ℝ)
    have hs_add : ∀ k, s k + (delta : WithBot ℝ) = t k := fun k ↦ by
      cases hk : t k using WithBot.recBotCoe <;> simp [s, hk, ← WithBot.coe_add]
    have hs_le : ∀ k, s k ≤ (0 : WithBot ℝ) := fun k ↦ by
      have hle := (le_ciSup (Set.finite_range t).bddAbove k).trans_eq hk₀.symm
      cases hk : t k using WithBot.recBotCoe with
      | bot => simp [s, hk]
      | coe r =>
        rw [hk, WithBot.coe_le_coe] at hle
        simpa [s, hk, ← WithBot.coe_zero, WithBot.coe_le_coe] using sub_nonpos.mpr hle
    refine ⟨delta, s, le_antisymm (ciSup_le hs_le)
      ((by simp [s, ← hdelta] : s k₀ = 0) ▸ le_ciSup (Set.finite_range s).bddAbove k₀),
      fun i ↦ (hxi i).trans ?_⟩
    congr 1; ext k; rw [add_comm (A k i) delta, WithBot.coe_add, ← add_assoc, hs_add k]
  · rintro ⟨delta, s, hs0, hxi⟩; obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := s)
    refine ⟨fun k ↦ s k + (delta : WithBot ℝ), ⟨k₀, by simp [hk₀.trans hs0]⟩, fun i ↦ ?_⟩
    rw [hxi i]; congr 1; ext k; rw [add_comm (A k i) delta, WithBot.coe_add, ← add_assoc]

/-- Tropical translation-homothetic hull identity
$Cc^{\sigma_\infty}(A) = Co^{\sigma_\infty}(Th(A))$ for the Max-Plus semiring. -/
theorem tropCanonicalHullMax_eq_sUnion_maxPlus_transHomogHull {l d : ℕ}
    (A : Fin l → Fin d → ℝ) :
    tropCanonicalHullMax A = {x | ∃ m : ℕ, ∃ F : Fin m → Fin d → ℝ,
      0 < m ∧ (∀ r, F r ∈ transHomogHull (Set.range A)) ∧ x ∈ maxPlusConvexHull F} := by
  classical
  ext x; constructor
  · intro hx; rcases Nat.eq_zero_or_pos l with rfl | hl
    · rcases hx with ⟨_, ⟨k, _⟩, _⟩; exact Fin.elim0 k
    · rw [tropCanonicalHullMax_eq_iUnion_maxPlus_add hl] at hx
      obtain ⟨delta, hxd⟩ := Set.mem_iUnion.mp hx
      exact ⟨l, fun k i ↦ A k i + delta, hl, fun k ↦ ⟨A k, ⟨k, rfl⟩, delta, rfl⟩, hxd⟩
  · rintro ⟨m, F, hm, hF, u, hu0, hxi⟩; have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    obtain ⟨_, ⟨k₀, rfl⟩, _, _⟩ := hF ⟨0, hm⟩; have : Nonempty (Fin l) := ⟨k₀⟩
    choose v hv delta hF_eq using hF; choose idx hidx using hv
    let t : Fin l → WithBot ℝ := fun k ↦
      (Finset.univ.filter fun r : Fin m ↦ idx r = k).sup fun r ↦ u r + (delta r : WithBot ℝ)
    obtain ⟨r₀, hr₀⟩ := exists_eq_ciSup_of_finite (f := u)
    have htr₀ : t (idx r₀) ≠ ⊥ := fun hbot ↦ by
      have hle : u r₀ + (delta r₀ : WithBot ℝ) ≤ t (idx r₀) := Finset.le_sup
        (f := fun r ↦ u r + (delta r : WithBot ℝ)) (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, rfl⟩)
      rw [hr₀.trans hu0, zero_add, hbot] at hle; exact WithBot.coe_ne_bot (le_antisymm hle bot_le)
    refine ⟨t, ⟨idx r₀, htr₀⟩, fun i ↦ le_antisymm ?_ ?_⟩
    · rw [hxi i]; refine ciSup_le fun r ↦ ?_
      have hFi : (F r i : WithBot ℝ) = (delta r : WithBot ℝ) + (A (idx r) i : WithBot ℝ) := by
        rw [congrFun (hF_eq r) i, ← hidx r, add_comm (A (idx r) i) (delta r), WithBot.coe_add]
      have hle_t : u r + (delta r : WithBot ℝ) ≤ t (idx r) := Finset.le_sup
        (f := fun r' ↦ u r' + (delta r' : WithBot ℝ))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩)
      exact ((by rw [hFi, add_assoc] : u r + (F r i : WithBot ℝ) =
        (u r + (delta r : WithBot ℝ)) + (A (idx r) i : WithBot ℝ)).trans_le
        (add_le_add_left hle_t _)).trans
        (le_ciSup (Set.finite_range fun k ↦ t k + (A k i : WithBot ℝ)).bddAbove (idx r))
    · refine ciSup_le fun k ↦ ?_; set S := Finset.univ.filter fun r : Fin m ↦ idx r = k
      rcases S.eq_empty_or_nonempty with hS | hS
      · change (S.sup fun r ↦ u r + (delta r : WithBot ℝ)) + (A k i : WithBot ℝ) ≤ (x i : WithBot ℝ)
        rw [hS, Finset.sup_empty, WithBot.bot_add]; exact bot_le
      · obtain ⟨r₁, hr₁, hr₁_sup⟩ := Finset.exists_mem_eq_sup S hS
          (fun r ↦ u r + (delta r : WithBot ℝ))
        have hFi : (F r₁ i : WithBot ℝ) = (delta r₁ : WithBot ℝ) + (A k i : WithBot ℝ) := by
          rw [congrFun (hF_eq r₁) i, ← hidx r₁, (Finset.mem_filter.mp hr₁).2,
            add_comm (A k i) (delta r₁), WithBot.coe_add]
        change (S.sup fun r ↦ u r + (delta r : WithBot ℝ)) + (A k i : WithBot ℝ) ≤ (x i : WithBot ℝ)
        rw [hr₁_sup, add_assoc, ← hFi, hxi i]
        exact le_ciSup (Set.finite_range fun r ↦ u r + (F r i : WithBot ℝ)).bddAbove r₁

/-- For $l \ge 1$, $Cc^{\sigma_{-\infty}}(A)$ equals the union of $Co^{\sigma_{-\infty}}(A +
\delta \mathbf{1})$ over $\delta \in \mathbb{R}$. -/
theorem tropCanonicalHullMin_eq_iUnion_minPlus_add {l d : ℕ} (hl : 0 < l)
    (A : Fin l → Fin d → ℝ) :
    tropCanonicalHullMin A = ⋃ delta : ℝ, minPlusConvexHull (fun k i ↦ A k i + delta) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  ext x; simp only [mem_tropCanonicalHullMin_iff, Set.mem_iUnion, mem_minPlusConvexHull_local]
  constructor
  · rintro ⟨t, ⟨k₁, hk₁⟩, hxi⟩; obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := t)
    have hne : t k₀ ≠ ⊤ := fun ht ↦
      hk₁ (le_antisymm le_top (ht ▸ hk₀ ▸ ciInf_le (Set.finite_range t).bddBelow k₁))
    lift t k₀ to ℝ using hne with delta hdelta
    let s : Fin l → WithTop ℝ := fun k ↦
      match t k with | ⊤ => ⊤ | (r : ℝ) => ((r - delta : ℝ) : WithTop ℝ)
    have hs_add : ∀ k, s k + (delta : WithTop ℝ) = t k := fun k ↦ by
      cases hk : t k using WithTop.recTopCoe with
      | top => simp [s, hk]
      | coe r => dsimp only [s]; rw [hk, ← WithTop.coe_add, sub_add_cancel]
    have hs_ge : ∀ k, (0 : WithTop ℝ) ≤ s k := fun k ↦ by
      have hle := hk₀.trans_le (ciInf_le (Set.finite_range t).bddBelow k)
      cases hk : t k using WithTop.recTopCoe with
      | top => simp [s, hk]
      | coe r =>
        rw [hk, WithTop.coe_le_coe] at hle; dsimp only [s]; rw [hk]
        exact WithTop.coe_nonneg.mpr (sub_nonneg.mpr hle)
    refine ⟨delta, s, le_antisymm ((by simp [s, ← hdelta] : s k₀ = 0) ▸ ciInf_le
      (Set.finite_range s).bddBelow k₀) (le_ciInf hs_ge), fun i ↦ (hxi i).trans ?_⟩
    congr 1; ext k; rw [add_comm (A k i) delta, WithTop.coe_add, ← add_assoc, hs_add k]
  · rintro ⟨delta, s, hs0, hxi⟩; obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := s)
    refine ⟨fun k ↦ s k + (delta : WithTop ℝ), ⟨k₀, by simp [hk₀.trans hs0]⟩, fun i ↦ ?_⟩
    rw [hxi i]; congr 1; ext k; rw [add_comm (A k i) delta, WithTop.coe_add, ← add_assoc]

/-- Tropical translation-homothetic hull identity $Cc^{\sigma_{-\infty}}(A) =
Co^{\sigma_{-\infty}}(Th(A))$ for the Min-Plus semiring. -/
theorem tropCanonicalHullMin_eq_sUnion_minPlus_transHomogHull {l d : ℕ}
    (A : Fin l → Fin d → ℝ) :
    tropCanonicalHullMin A = {x | ∃ m : ℕ, ∃ F : Fin m → Fin d → ℝ,
      0 < m ∧ (∀ r, F r ∈ transHomogHull (Set.range A)) ∧ x ∈ minPlusConvexHull F} := by
  classical
  ext x; constructor
  · intro hx; rcases Nat.eq_zero_or_pos l with rfl | hl
    · rcases hx with ⟨_, ⟨k, _⟩, _⟩; exact Fin.elim0 k
    · rw [tropCanonicalHullMin_eq_iUnion_minPlus_add hl] at hx
      obtain ⟨delta, hxd⟩ := Set.mem_iUnion.mp hx
      exact ⟨l, fun k i ↦ A k i + delta, hl, fun k ↦ ⟨A k, ⟨k, rfl⟩, delta, rfl⟩, hxd⟩
  · rintro ⟨m, F, hm, hF, u, hu0, hxi⟩; have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    obtain ⟨_, ⟨k₀, rfl⟩, _, _⟩ := hF ⟨0, hm⟩; have : Nonempty (Fin l) := ⟨k₀⟩
    choose v hv delta hF_eq using hF; choose idx hidx using hv
    let t : Fin l → WithTop ℝ := fun k ↦
      (Finset.univ.filter fun r : Fin m ↦ idx r = k).inf fun r ↦ u r + (delta r : WithTop ℝ)
    obtain ⟨r₀, hr₀⟩ := exists_eq_ciInf_of_finite (f := u)
    have htr₀ : t (idx r₀) ≠ ⊤ := fun htop ↦ by
      have hle : t (idx r₀) ≤ u r₀ + (delta r₀ : WithTop ℝ) := Finset.inf_le
        (f := fun r ↦ u r + (delta r : WithTop ℝ)) (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, rfl⟩)
      rw [hr₀.trans hu0, zero_add, htop] at hle; exact WithTop.coe_ne_top (le_antisymm le_top hle)
    refine ⟨t, ⟨idx r₀, htr₀⟩, fun i ↦ le_antisymm ?_ ?_⟩
    · refine le_ciInf fun k ↦ ?_; set S := Finset.univ.filter fun r : Fin m ↦ idx r = k
      rcases S.eq_empty_or_nonempty with hS | hS
      · change (x i : WithTop ℝ) ≤ (S.inf fun r ↦ u r + (delta r : WithTop ℝ)) + (A k i : WithTop ℝ)
        rw [hS, Finset.inf_empty, WithTop.top_add]; exact le_top
      · obtain ⟨r₁, hr₁, hr₁_inf⟩ := Finset.exists_mem_eq_inf S hS
          (fun r ↦ u r + (delta r : WithTop ℝ))
        have hFi : (F r₁ i : WithTop ℝ) = (delta r₁ : WithTop ℝ) + (A k i : WithTop ℝ) := by
          rw [congrFun (hF_eq r₁) i, ← hidx r₁, (Finset.mem_filter.mp hr₁).2,
            add_comm (A k i) (delta r₁), WithTop.coe_add]
        change (x i : WithTop ℝ) ≤ (S.inf fun r ↦ u r + (delta r : WithTop ℝ)) + (A k i : WithTop ℝ)
        rw [hr₁_inf, add_assoc, ← hFi, hxi i]
        exact ciInf_le (Set.finite_range fun r ↦ u r + (F r i : WithTop ℝ)).bddBelow r₁
    · rw [hxi i]; refine le_ciInf fun r ↦ ?_
      have hFi : (F r i : WithTop ℝ) = (delta r : WithTop ℝ) + (A (idx r) i : WithTop ℝ) := by
        rw [congrFun (hF_eq r) i, ← hidx r, add_comm (A (idx r) i) (delta r), WithTop.coe_add]
      have hle_t : t (idx r) ≤ u r + (delta r : WithTop ℝ) := Finset.inf_le
        (f := fun r' ↦ u r' + (delta r' : WithTop ℝ))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩)
      exact (ciInf_le (Set.finite_range fun k ↦ t k + (A k i : WithTop ℝ)).bddBelow (idx r)).trans
        ((add_le_add_left hle_t _).trans_eq (by rw [hFi, add_assoc]))

end SpansAndCanonicalHulls

/-! ### Part 2: Tropical VRS and CRS Production Models and Axioms (§5.1) -/

section TropicalModelsAndAxioms

private lemma coe_ciSup_fin_withBot {l : ℕ} (hl : 0 < l) (f : Fin l → ℝ) :
    ((⨆ k, f k : ℝ) : WithBot ℝ) = ⨆ k, (f k : WithBot ℝ) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := f)
  refine le_antisymm ?_
    (ciSup_le fun k ↦ WithBot.coe_le_coe.mpr (le_ciSup (Set.finite_range f).bddAbove k))
  simpa [← hk₀] using le_ciSup (Set.finite_range (fun k ↦ (f k : WithBot ℝ))).bddAbove k₀

private lemma isStronglyDisposable_add_cone_inter_trop {m n : ℕ}
    (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    IsStronglyDisposable ((C + freeDisposalCone m n) ∩
      (nonnegOrthant m ×ˢ nonnegOrthant n)) := by
  rw [isStronglyDisposable_iff_add]; ext z; simp only [Set.mem_inter_iff, Set.mem_add]
  constructor
  · rintro ⟨⟨q, hq, k, hk, rfl⟩, hz⟩
    exact ⟨⟨q + k, ⟨⟨q, hq, k, hk, rfl⟩, hz⟩, 0, zero_mem_freeDisposalCone m n, add_zero _⟩, hz⟩
  · rintro ⟨⟨_, ⟨⟨q, hq, k₁, hk₁, rfl⟩, _⟩, k₂, hk₂, rfl⟩, hz⟩
    exact ⟨⟨q, hq, k₁ + k₂, add_mem_freeDisposalCone hk₁ hk₂, by abel⟩, hz⟩

private lemma dist_pi_zero_le_nonneg_trop {d : ℕ} {v : Fin d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, 0 ≤ v i) (hle : ∀ i, v i ≤ C) : dist v 0 ≤ C :=
  (dist_pi_le_iff hC).2 fun i ↦ by
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hv i)]; exact hle i

private noncomputable def botVal : WithBot ℝ → ℝ | ⊥ => 0 | (r : ℝ) => r
private lemma coe_botVal {w : WithBot ℝ} (hw : w ≠ ⊥) : (botVal w : WithBot ℝ) = w := by
  cases w using WithBot.recBotCoe with | bot => exact absurd rfl hw | coe _ => rfl

private noncomputable def topVal : WithTop ℝ → ℝ | ⊤ => 0 | (r : ℝ) => r
private lemma coe_topVal {w : WithTop ℝ} (hw : w ≠ ⊤) : (topVal w : WithTop ℝ) = w := by
  cases w using WithTop.recTopCoe with | top => exact absurd rfl hw | coe _ => rfl

private def negBotTop : WithBot ℝ → WithTop ℝ | ⊥ => ⊤ | (r : ℝ) => ((-r : ℝ) : WithTop ℝ)
private def negTopBot : WithTop ℝ → WithBot ℝ | ⊤ => ⊥ | (r : ℝ) => ((-r : ℝ) : WithBot ℝ)
private lemma negBotTop_coe (r : ℝ) : negBotTop (r : WithBot ℝ) = ((-r : ℝ) : WithTop ℝ) := rfl
private lemma negTopBot_coe (r : ℝ) : negTopBot (r : WithTop ℝ) = ((-r : ℝ) : WithBot ℝ) := rfl

private lemma negTopBot_negBotTop (w : WithBot ℝ) : negTopBot (negBotTop w) = w := by
  cases w using WithBot.recBotCoe with
  | bot => rfl | coe r => rw [negBotTop_coe, negTopBot_coe, neg_neg]
private lemma negBotTop_negTopBot (w : WithTop ℝ) : negBotTop (negTopBot w) = w := by
  cases w using WithTop.recTopCoe with
  | top => rfl | coe r => rw [negTopBot_coe, negBotTop_coe, neg_neg]
private lemma negBotTop_le_iff {a b : WithBot ℝ} : negBotTop b ≤ negBotTop a ↔ a ≤ b := by
  cases a using WithBot.recBotCoe with
  | bot => cases b using WithBot.recBotCoe <;> simp [negBotTop]
  | coe r =>
    cases b using WithBot.recBotCoe with
    | bot => simp [negBotTop]
    | coe s => rw [negBotTop_coe, negBotTop_coe, WithTop.coe_le_coe, WithBot.coe_le_coe,
        neg_le_neg_iff]
private lemma negBotTop_add_coe (t : WithBot ℝ) (a : ℝ) :
    negBotTop (t + (a : WithBot ℝ)) = negBotTop t + ((-a : ℝ) : WithTop ℝ) := by
  cases t using WithBot.recBotCoe with
  | bot => rfl
  | coe r =>
    rw [← WithBot.coe_add, negBotTop_coe, negBotTop_coe, ← WithTop.coe_add, neg_add_rev, add_comm]
private lemma negBotTop_iSup_fin {l : ℕ} (hl : 0 < l) (f : Fin l → WithBot ℝ) :
    negBotTop (⨆ k, f k) = ⨅ k, negBotTop (f k) := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := f)
  refine le_antisymm (le_ciInf fun k ↦ negBotTop_le_iff.mpr
    (le_ciSup (Set.finite_range f).bddAbove k)) ?_
  rw [← hk₀]; exact ciInf_le (Set.finite_range fun k ↦ negBotTop (f k)).bddBelow k₀

/-- Negated input-output swapped dataset $((-y_k, -x_k))_k$ for Max-Plus/Min-Plus duality. -/
def negSwapData {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Fin l → (Fin n → ℝ) × (Fin m → ℝ) := fun k ↦ (-(A k).2, -(A k).1)
@[simp, grind =] theorem negSwapData_apply {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (k : Fin l) :
    negSwapData A k = (-(A k).2, -(A k).1) := rfl

private def negSwapHomeo (m n : ℕ) :
    ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₜ ((Fin n → ℝ) × (Fin m → ℝ)) where
  toFun p := (-p.2, -p.1)
  invFun q := (-q.2, -q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  continuous_toFun := continuous_snd.neg.prodMk continuous_fst.neg
  continuous_invFun := continuous_snd.neg.prodMk continuous_fst.neg

/-- Untruncated Max-Plus VRS hull-plus-cone set $Co^{\sigma_\infty}(A) + K$ in
$\mathbb{R}^m \times \mathbb{R}^n$. -/
def tropVRSHullMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | ∃ t : Fin l → WithBot ℝ, (⨆ k, t k = (0 : WithBot ℝ)) ∧
    (∀ i, (⨆ k, t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
    (∀ j, (p.2 j : WithBot ℝ) ≤ ⨆ k, t k + ((A k).2 j : WithBot ℝ))}

/-- Untruncated Max-Plus CRS hull-plus-cone set $Cc^{\sigma_\infty}(A) + K$ in
$\mathbb{R}^m \times \mathbb{R}^n$. -/
def tropCRSHullMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | ∃ t : Fin l → WithBot ℝ, (∃ k, t k ≠ ⊥) ∧
    (∀ i, (⨆ k, t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
    (∀ j, (p.2 j : WithBot ℝ) ≤ ⨆ k, t k + ((A k).2 j : WithBot ℝ))}

/-- Untruncated Min-Plus VRS hull-plus-cone set $Co^{\sigma_{-\infty}}(A) + K$ in
$\mathbb{R}^m \times \mathbb{R}^n$. -/
def tropVRSHullMin {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | ∃ t : Fin l → WithTop ℝ, (⨅ k, t k = (0 : WithTop ℝ)) ∧
    (∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
    (∀ j, (p.2 j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ))}

/-- Untruncated Min-Plus CRS hull-plus-cone set $Cc^{\sigma_{-\infty}}(A) + K$ in
$\mathbb{R}^m \times \mathbb{R}^n$. -/
def tropCRSHullMin {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | ∃ t : Fin l → WithTop ℝ, (∃ k, t k ≠ ⊤) ∧
    (∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
    (∀ j, (p.2 j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ))}

private lemma negTopBot_ineqs_iff {l m n : ℕ} (hl : 0 < l)
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (t : Fin l → WithTop ℝ) :
    ((∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (x i : WithTop ℝ)) ∧
      (∀ j, (y j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ))) ↔
    ((∀ j, (⨆ k, negTopBot (t k) + ((-(A k).2 j : ℝ) : WithBot ℝ)) ≤
        ((-y j : ℝ) : WithBot ℝ)) ∧
      (∀ i, ((-x i : ℝ) : WithBot ℝ) ≤
        ⨆ k, negTopBot (t k) + ((-(A k).1 i : ℝ) : WithBot ℝ))) := by
  have h1 : ∀ (a : Fin l → ℝ) (z : ℝ), (z : WithTop ℝ) ≤ ⨅ k, t k + (a k : WithTop ℝ) ↔
      (⨆ k, negTopBot (t k) + ((-a k : ℝ) : WithBot ℝ)) ≤ ((-z : ℝ) : WithBot ℝ) := fun a z ↦ by
    rw [← negBotTop_le_iff, negBotTop_iSup_fin hl]
    simp_rw [negBotTop_add_coe, negBotTop_negTopBot, neg_neg, negBotTop_coe, neg_neg]
  have h2 : ∀ (a : Fin l → ℝ) (z : ℝ), (⨅ k, t k + (a k : WithTop ℝ)) ≤ (z : WithTop ℝ) ↔
      ((-z : ℝ) : WithBot ℝ) ≤ ⨆ k, negTopBot (t k) + ((-a k : ℝ) : WithBot ℝ) := fun a z ↦ by
    rw [← negBotTop_le_iff, negBotTop_iSup_fin hl]
    simp_rw [negBotTop_add_coe, negBotTop_negTopBot, neg_neg, negBotTop_coe, neg_neg]
  exact ⟨fun ⟨hle, hge⟩ ↦ ⟨fun j ↦ (h1 _ _).mp (hge j), fun i ↦ (h2 _ _).mp (hle i)⟩,
    fun ⟨hj, hi⟩ ↦ ⟨fun i ↦ (h2 _ _).mpr (hi i), fun j ↦ (h1 _ _).mpr (hj j)⟩⟩

private lemma mem_tropVRSHullMin_iff_negSwap {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ} :
    (x, y) ∈ tropVRSHullMin A ↔ (-y, -x) ∈ tropVRSHullMax (negSwapData A) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · constructor <;> rintro ⟨_, ht, _⟩ <;> simp at ht
  · constructor
    · rintro ⟨t, ht0, hle, hge⟩
      refine ⟨fun k ↦ negTopBot (t k), ?_, ((negTopBot_ineqs_iff hl t).mp ⟨hle, hge⟩).1,
        ((negTopBot_ineqs_iff hl t).mp ⟨hle, hge⟩).2⟩
      have h0 : negBotTop (⨆ k, negTopBot (t k)) = 0 := by
        rw [negBotTop_iSup_fin hl]; simp_rw [negBotTop_negTopBot]; exact ht0
      cases hz : ⨆ k, negTopBot (t k) using WithBot.recBotCoe with
      | bot => simp [hz, negBotTop] at h0
      | coe r =>
        rw [hz, negBotTop_coe, ← WithTop.coe_zero, WithTop.coe_eq_coe, neg_eq_zero] at h0
        simp [h0]
    · rintro ⟨t, ht0, hle, hge⟩
      have hin := (@negTopBot_ineqs_iff l m n hl A x y (fun k ↦ negBotTop (t k))).mpr
        ⟨fun j ↦ by simp_rw [negTopBot_negBotTop]; exact hle j,
         fun i ↦ by simp_rw [negTopBot_negBotTop]; exact hge i⟩
      refine ⟨fun k ↦ negBotTop (t k), ?_, hin.1, hin.2⟩
      rw [← negBotTop_iSup_fin hl, ht0, ← WithBot.coe_zero, negBotTop_coe, neg_zero,
        WithTop.coe_zero]

private lemma mem_tropCRSHullMin_iff_negSwap {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {x : Fin m → ℝ} {y : Fin n → ℝ} :
    (x, y) ∈ tropCRSHullMin A ↔ (-y, -x) ∈ tropCRSHullMax (negSwapData A) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · constructor <;> rintro ⟨_, ⟨k, _⟩, _⟩ <;> exact Fin.elim0 k
  · constructor
    · rintro ⟨t, ⟨k₀, hk₀⟩, hle, hge⟩
      refine ⟨fun k ↦ negTopBot (t k), ⟨k₀, by cases h : t k₀ using WithTop.recTopCoe with
        | top => exact absurd h hk₀ | coe _ => simp [h, negTopBot_coe]⟩,
        ((negTopBot_ineqs_iff hl t).mp ⟨hle, hge⟩).1,
        ((negTopBot_ineqs_iff hl t).mp ⟨hle, hge⟩).2⟩
    · rintro ⟨t, ⟨k₀, hk₀⟩, hle, hge⟩
      have hin := (@negTopBot_ineqs_iff l m n hl A x y (fun k ↦ negBotTop (t k))).mpr
        ⟨fun j ↦ by simp_rw [negTopBot_negBotTop]; exact hle j,
         fun i ↦ by simp_rw [negTopBot_negBotTop]; exact hge i⟩
      exact ⟨fun k ↦ negBotTop (t k), ⟨k₀, by cases h : t k₀ using WithBot.recBotCoe with
        | bot => exact absurd h hk₀ | coe _ => simp [h, negBotTop_coe]⟩, hin.1, hin.2⟩

/-- Max-Plus VRS production technology $T_{\mathbb{Q}_\infty, V}(A)$. -/
def tropVRSTechMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := tropVRSHullMax A ∩ (nonnegOrthant m ×ˢ nonnegOrthant n)
theorem tropVRSTechMax_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    tropVRSTechMax A = {p | p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → WithBot ℝ, (⨆ k, t k = (0 : WithBot ℝ)) ∧
        (∀ i, (⨆ k, t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
        (∀ j, (p.2 j : WithBot ℝ) ≤ ⨆ k, t k + ((A k).2 j : WithBot ℝ))} := by
  ext p; simp [tropVRSTechMax, tropVRSHullMax]; tauto
theorem mem_tropVRSTechMax_iff {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropVRSTechMax A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → WithBot ℝ, (⨆ k, t k = (0 : WithBot ℝ)) ∧
        (∀ i, (⨆ k, t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
        (∀ j, (p.2 j : WithBot ℝ) ≤ ⨆ k, t k + ((A k).2 j : WithBot ℝ)) := by
  rw [tropVRSTechMax_def]; rfl

/-- Max-Plus CRS production technology $T_{\mathbb{Q}_\infty, C}(A)$. -/
def tropCRSTechMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := tropCRSHullMax A ∩ (nonnegOrthant m ×ˢ nonnegOrthant n)
theorem tropCRSTechMax_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    tropCRSTechMax A = {p | p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → WithBot ℝ, (∃ k, t k ≠ ⊥) ∧
        (∀ i, (⨆ k, t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
        (∀ j, (p.2 j : WithBot ℝ) ≤ ⨆ k, t k + ((A k).2 j : WithBot ℝ))} := by
  ext p; simp [tropCRSTechMax, tropCRSHullMax]; tauto
theorem mem_tropCRSTechMax_iff {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropCRSTechMax A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → WithBot ℝ, (∃ k, t k ≠ ⊥) ∧
        (∀ i, (⨆ k, t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
        (∀ j, (p.2 j : WithBot ℝ) ≤ ⨆ k, t k + ((A k).2 j : WithBot ℝ)) := by
  rw [tropCRSTechMax_def]; rfl

/-- Min-Plus VRS production technology $T_{\mathbb{Q}_{-\infty}, V}(A)$. -/
def tropVRSTechMin {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := tropVRSHullMin A ∩ (nonnegOrthant m ×ˢ nonnegOrthant n)
theorem tropVRSTechMin_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    tropVRSTechMin A = {p | p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → WithTop ℝ, (⨅ k, t k = (0 : WithTop ℝ)) ∧
        (∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
        (∀ j, (p.2 j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ))} := by
  ext p; simp [tropVRSTechMin, tropVRSHullMin]; tauto
theorem mem_tropVRSTechMin_iff {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropVRSTechMin A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → WithTop ℝ, (⨅ k, t k = (0 : WithTop ℝ)) ∧
        (∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
        (∀ j, (p.2 j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ)) := by
  rw [tropVRSTechMin_def]; rfl

/-- Min-Plus CRS production technology $T_{\mathbb{Q}_{-\infty}, C}(A)$. -/
def tropCRSTechMin {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) := tropCRSHullMin A ∩ (nonnegOrthant m ×ˢ nonnegOrthant n)
theorem tropCRSTechMin_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    tropCRSTechMin A = {p | p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → WithTop ℝ, (∃ k, t k ≠ ⊤) ∧
        (∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
        (∀ j, (p.2 j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ))} := by
  ext p; simp [tropCRSTechMin, tropCRSHullMin]; tauto
theorem mem_tropCRSTechMin_iff {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropCRSTechMin A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → WithTop ℝ, (∃ k, t k ≠ ⊤) ∧
        (∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
        (∀ j, (p.2 j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ)) := by
  rw [tropCRSTechMin_def]; rfl

private lemma mem_maxTropical_aux {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} {P : (Fin l → WithBot ℝ) → Prop}
    {Q : (Fin l → MaxTropical (WithBot ℝ)) → Prop}
    (hPQ : ∀ t, P t → Q fun k ↦ MaxTropical.trop (t k))
    (hQP : ∀ w, Q w → P fun k ↦ MaxTropical.untrop (w k)) :
    (∃ t, P t ∧ (∀ i, (⨆ k, t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
      (∀ j, (p.2 j : WithBot ℝ) ≤ ⨆ k, t k + ((A k).2 j : WithBot ℝ))) ↔
    (∃ w, Q w ∧ (∀ i, ∑ k, w k * MaxTropical.trop ((A k).1 i : WithBot ℝ) ≤
        MaxTropical.trop (p.1 i : WithBot ℝ)) ∧
      (∀ j, MaxTropical.trop (p.2 j : WithBot ℝ) ≤
        ∑ k, w k * MaxTropical.trop ((A k).2 j : WithBot ℝ))) :=
  ⟨fun ⟨t, ht, h1, h2⟩ ↦ ⟨fun k ↦ MaxTropical.trop (t k), hPQ t ht,
    fun i ↦ by rw [← MaxTropical.untrop_le_iff, MaxTropical.untrop_sum]; simpa using h1 i,
    fun j ↦ by rw [← MaxTropical.untrop_le_iff, MaxTropical.untrop_sum]; simpa using h2 j⟩,
   fun ⟨w, hw, h1, h2⟩ ↦ ⟨fun k ↦ MaxTropical.untrop (w k), hQP w hw,
    fun i ↦ by simpa [MaxTropical.untrop_sum] using MaxTropical.untrop_le_iff.mpr (h1 i),
    fun j ↦ by simpa [MaxTropical.untrop_sum] using MaxTropical.untrop_le_iff.mpr (h2 j)⟩⟩

private lemma mem_minTropical_aux {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} {P : (Fin l → WithTop ℝ) → Prop}
    {Q : (Fin l → MinTropical (WithTop ℝ)) → Prop}
    (hPQ : ∀ t, P t → Q fun k ↦ MinTropical.trop (t k))
    (hQP : ∀ w, Q w → P fun k ↦ MinTropical.untrop (w k)) :
    (∃ t, P t ∧ (∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
      (∀ j, (p.2 j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ))) ↔
    (∃ w, Q w ∧ (∀ i, ∑ k, w k * MinTropical.trop ((A k).1 i : WithTop ℝ) ≤
        MinTropical.trop (p.1 i : WithTop ℝ)) ∧
      (∀ j, MinTropical.trop (p.2 j : WithTop ℝ) ≤
        ∑ k, w k * MinTropical.trop ((A k).2 j : WithTop ℝ))) :=
  ⟨fun ⟨t, ht, h1, h2⟩ ↦ ⟨fun k ↦ MinTropical.trop (t k), hPQ t ht,
    fun i ↦ by rw [← MinTropical.untrop_le_iff, MinTropical.untrop_sum]; simpa using h1 i,
    fun j ↦ by rw [← MinTropical.untrop_le_iff, MinTropical.untrop_sum]; simpa using h2 j⟩,
   fun ⟨w, hw, h1, h2⟩ ↦ ⟨fun k ↦ MinTropical.untrop (w k), hQP w hw,
    fun i ↦ by simpa [MinTropical.untrop_sum] using MinTropical.untrop_le_iff.mpr (h1 i),
    fun j ↦ by simpa [MinTropical.untrop_sum] using MinTropical.untrop_le_iff.mpr (h2 j)⟩⟩

theorem mem_tropVRSTechMax_iff_maxTropical {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropVRSTechMax A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ w : Fin l → MaxTropical (WithBot ℝ), (∑ k, w k = 1) ∧
        (∀ i, ∑ k, w k * MaxTropical.trop ((A k).1 i : WithBot ℝ) ≤
          MaxTropical.trop (p.1 i : WithBot ℝ)) ∧
        (∀ j, MaxTropical.trop (p.2 j : WithBot ℝ) ≤
          ∑ k, w k * MaxTropical.trop ((A k).2 j : WithBot ℝ)) := by
  rw [mem_tropVRSTechMax_iff]; exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    mem_maxTropical_aux
      (fun _ ht0 ↦ MaxTropical.untrop_injective (by rw [MaxTropical.untrop_sum]; simpa using ht0))
      (fun _ hw1 ↦ by simpa [MaxTropical.untrop_sum] using congrArg MaxTropical.untrop hw1)

theorem mem_tropCRSTechMax_iff_maxTropical {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropCRSTechMax A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ w : Fin l → MaxTropical (WithBot ℝ), (∃ k, w k ≠ 0) ∧
        (∀ i, ∑ k, w k * MaxTropical.trop ((A k).1 i : WithBot ℝ) ≤
          MaxTropical.trop (p.1 i : WithBot ℝ)) ∧
        (∀ j, MaxTropical.trop (p.2 j : WithBot ℝ) ≤
          ∑ k, w k * MaxTropical.trop ((A k).2 j : WithBot ℝ)) := by
  rw [mem_tropCRSTechMax_iff]; exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    mem_maxTropical_aux
      (fun _ ⟨k, hk⟩ ↦ ⟨k, fun h0 ↦ hk (congrArg MaxTropical.untrop h0)⟩)
      (fun _ ⟨k, hk⟩ ↦ ⟨k, fun hb ↦ hk (MaxTropical.untrop_injective (by simpa using hb))⟩)

theorem mem_tropVRSTechMin_iff_minTropical {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropVRSTechMin A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ w : Fin l → MinTropical (WithTop ℝ), (∑ k, w k = 1) ∧
        (∀ i, ∑ k, w k * MinTropical.trop ((A k).1 i : WithTop ℝ) ≤
          MinTropical.trop (p.1 i : WithTop ℝ)) ∧
        (∀ j, MinTropical.trop (p.2 j : WithTop ℝ) ≤
          ∑ k, w k * MinTropical.trop ((A k).2 j : WithTop ℝ)) := by
  rw [mem_tropVRSTechMin_iff]; exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    mem_minTropical_aux
      (fun _ ht0 ↦ MinTropical.untrop_injective (by rw [MinTropical.untrop_sum]; simpa using ht0))
      (fun _ hw1 ↦ by simpa [MinTropical.untrop_sum] using congrArg MinTropical.untrop hw1)

theorem mem_tropCRSTechMin_iff_minTropical {l m n : ℕ}
    {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ tropCRSTechMin A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ w : Fin l → MinTropical (WithTop ℝ), (∃ k, w k ≠ 0) ∧
        (∀ i, ∑ k, w k * MinTropical.trop ((A k).1 i : WithTop ℝ) ≤
          MinTropical.trop (p.1 i : WithTop ℝ)) ∧
        (∀ j, MinTropical.trop (p.2 j : WithTop ℝ) ≤
          ∑ k, w k * MinTropical.trop ((A k).2 j : WithTop ℝ)) := by
  rw [mem_tropCRSTechMin_iff]; exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    mem_minTropical_aux
      (fun _ ⟨k, hk⟩ ↦ ⟨k, fun h0 ↦ hk (congrArg MinTropical.untrop h0)⟩)
      (fun _ ⟨k, hk⟩ ↦ ⟨k, fun ht ↦ hk (MinTropical.untrop_injective (by simpa using ht))⟩)

/-- Inclusion of Max-Plus VRS technology into Max-Plus CRS technology. -/
theorem tropVRSTechMax_subset_tropCRSTechMax {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : tropVRSTechMax A ⊆ tropCRSTechMax A := by
  rintro p ⟨⟨t, ht0, hle, hge⟩, hnn⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl; · exact absurd ht0 (by simp)
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := t)
  exact ⟨⟨t, ⟨k₀, by simp [hk₀.trans ht0]⟩, hle, hge⟩, hnn⟩

/-- Inclusion of Min-Plus VRS technology into Min-Plus CRS technology. -/
theorem tropVRSTechMin_subset_tropCRSTechMin {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : tropVRSTechMin A ⊆ tropCRSTechMin A := by
  rintro p ⟨⟨t, ht0, hle, hge⟩, hnn⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl; · exact absurd ht0 (by simp)
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := t)
  exact ⟨⟨t, ⟨k₀, by simp [hk₀.trans ht0]⟩, hle, hge⟩, hnn⟩

/-- Product Max-Plus convex hull $Co^{\sigma_\infty}(A)$ in $\mathbb{R}^m \times \mathbb{R}^n$.
-/
def tropProdConvexHullMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | ∃ t : Fin l → WithBot ℝ, (⨆ k, t k = (0 : WithBot ℝ)) ∧
    (∀ i, (p.1 i : WithBot ℝ) = ⨆ k, t k + ((A k).1 i : WithBot ℝ)) ∧
    (∀ j, (p.2 j : WithBot ℝ) = ⨆ k, t k + ((A k).2 j : WithBot ℝ))}

/-- Product Max-Plus canonical hull $Cc^{\sigma_\infty}(A)$ in $\mathbb{R}^m \times
\mathbb{R}^n$. -/
def tropProdCanonicalHullMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | ∃ t : Fin l → WithBot ℝ, (∃ k, t k ≠ ⊥) ∧
    (∀ i, (p.1 i : WithBot ℝ) = ⨆ k, t k + ((A k).1 i : WithBot ℝ)) ∧
    (∀ j, (p.2 j : WithBot ℝ) = ⨆ k, t k + ((A k).2 j : WithBot ℝ))}

/-- Product Min-Plus convex hull $Co^{\sigma_{-\infty}}(A)$ in $\mathbb{R}^m \times
\mathbb{R}^n$. -/
def tropProdConvexHullMin {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | ∃ t : Fin l → WithTop ℝ, (⨅ k, t k = (0 : WithTop ℝ)) ∧
    (∀ i, (p.1 i : WithTop ℝ) = ⨅ k, t k + ((A k).1 i : WithTop ℝ)) ∧
    (∀ j, (p.2 j : WithTop ℝ) = ⨅ k, t k + ((A k).2 j : WithTop ℝ))}

/-- Product Min-Plus canonical hull $Cc^{\sigma_{-\infty}}(A)$ in $\mathbb{R}^m \times
\mathbb{R}^n$. -/
def tropProdCanonicalHullMin {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | ∃ t : Fin l → WithTop ℝ, (∃ k, t k ≠ ⊤) ∧
    (∀ i, (p.1 i : WithTop ℝ) = ⨅ k, t k + ((A k).1 i : WithTop ℝ)) ∧
    (∀ j, (p.2 j : WithTop ℝ) = ⨅ k, t k + ((A k).2 j : WithTop ℝ))}

private lemma prodJoin_withBot_iff {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {x : Fin m → ℝ} {y : Fin n → ℝ} (t : Fin l → WithBot ℝ) :
    ((∀ i, (x i : WithBot ℝ) = ⨆ k, t k + ((A k).1 i : WithBot ℝ)) ∧
      (∀ j, (y j : WithBot ℝ) = ⨆ k, t k + ((A k).2 j : WithBot ℝ))) ↔
    ∀ q, (prodJoinHomeo m n (x, y) q : WithBot ℝ) =
      ⨆ k, t k + (prodJoinHomeo m n (A k) q : WithBot ℝ) := by
  simp_rw [prodJoinHomeo_apply_local]
  exact ⟨fun ⟨hx, hy⟩ q ↦ Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hx i)
    (fun j ↦ by simpa [Fin.append_right] using hy j) q,
   fun h ↦ ⟨fun i ↦ by simpa [Fin.append_left] using h (Fin.castAdd n i),
    fun j ↦ by simpa [Fin.append_right] using h (Fin.natAdd m j)⟩⟩

private lemma prodJoin_withTop_iff {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {x : Fin m → ℝ} {y : Fin n → ℝ} (t : Fin l → WithTop ℝ) :
    ((∀ i, (x i : WithTop ℝ) = ⨅ k, t k + ((A k).1 i : WithTop ℝ)) ∧
      (∀ j, (y j : WithTop ℝ) = ⨅ k, t k + ((A k).2 j : WithTop ℝ))) ↔
    ∀ q, (prodJoinHomeo m n (x, y) q : WithTop ℝ) =
      ⨅ k, t k + (prodJoinHomeo m n (A k) q : WithTop ℝ) := by
  simp_rw [prodJoinHomeo_apply_local]
  exact ⟨fun ⟨hx, hy⟩ q ↦ Fin.addCases (fun i ↦ by simpa [Fin.append_left] using hx i)
    (fun j ↦ by simpa [Fin.append_right] using hy j) q,
   fun h ↦ ⟨fun i ↦ by simpa [Fin.append_left] using h (Fin.castAdd n i),
    fun j ↦ by simpa [Fin.append_right] using h (Fin.natAdd m j)⟩⟩

/-- Identification of `tropProdConvexHullMax` with `maxPlusConvexHull`. -/
theorem tropProdConvexHullMax_eq_preimage_maxPlus {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : tropProdConvexHullMax A =
      (prodJoinHomeo m n) ⁻¹' maxPlusConvexHull (fun k ↦ prodJoinHomeo m n (A k)) := by
  ext ⟨x, y⟩; exact exists_congr fun t ↦ and_congr_right fun _ ↦ prodJoin_withBot_iff t
/-- Identification of `tropProdCanonicalHullMax` with `tropCanonicalHullMax`. -/
theorem tropProdCanonicalHullMax_eq_preimage_tropCanonicalHullMax {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : tropProdCanonicalHullMax A =
      (prodJoinHomeo m n) ⁻¹' tropCanonicalHullMax (fun k ↦ prodJoinHomeo m n (A k)) := by
  ext ⟨x, y⟩; exact exists_congr fun t ↦ and_congr_right fun _ ↦ prodJoin_withBot_iff t
/-- Identification of `tropProdConvexHullMin` with `minPlusConvexHull`. -/
theorem tropProdConvexHullMin_eq_preimage_minPlus {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : tropProdConvexHullMin A =
      (prodJoinHomeo m n) ⁻¹' minPlusConvexHull (fun k ↦ prodJoinHomeo m n (A k)) := by
  ext ⟨x, y⟩; exact exists_congr fun t ↦ and_congr_right fun _ ↦ prodJoin_withTop_iff t
/-- Identification of `tropProdCanonicalHullMin` with `tropCanonicalHullMin`. -/
theorem tropProdCanonicalHullMin_eq_preimage_tropCanonicalHullMin {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : tropProdCanonicalHullMin A =
      (prodJoinHomeo m n) ⁻¹' tropCanonicalHullMin (fun k ↦ prodJoinHomeo m n (A k)) := by
  ext ⟨x, y⟩; exact exists_congr fun t ↦ and_congr_right fun _ ↦ prodJoin_withTop_iff t

private lemma iSup_withBot_ne_bot {l : ℕ} {t : Fin l → WithBot ℝ} (ht : ∃ k, t k ≠ ⊥)
    (v : Fin l → ℝ) : (⨆ k, t k + (v k : WithBot ℝ)) ≠ ⊥ := by
  obtain ⟨k₀, hk₀⟩ := ht; intro hbot
  have hle : t k₀ + (v k₀ : WithBot ℝ) ≤ ⊥ :=
    hbot ▸ le_ciSup (Set.finite_range fun k ↦ t k + (v k : WithBot ℝ)).bddAbove k₀
  cases htk : t k₀ using WithBot.recBotCoe with
  | bot => exact hk₀ htk
  | coe r => rw [htk, ← WithBot.coe_add] at hle; exact WithBot.coe_ne_bot (le_antisymm hle bot_le)

private lemma iInf_withTop_ne_top {l : ℕ} {t : Fin l → WithTop ℝ} (ht : ∃ k, t k ≠ ⊤)
    (v : Fin l → ℝ) : (⨅ k, t k + (v k : WithTop ℝ)) ≠ ⊤ := by
  obtain ⟨k₀, hk₀⟩ := ht; intro htop
  have hle : ⊤ ≤ t k₀ + (v k₀ : WithTop ℝ) :=
    htop ▸ ciInf_le (Set.finite_range fun k ↦ t k + (v k : WithTop ℝ)).bddBelow k₀
  cases htk : t k₀ using WithTop.recTopCoe with
  | top => exact hk₀ htk
  | coe r => rw [htk, ← WithTop.coe_add] at hle; exact WithTop.coe_ne_top (le_antisymm le_top hle)

private lemma bot_hull_eq_add_cone {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    {P : (Fin l → WithBot ℝ) → Prop} (hP : ∀ t, P t → ∃ k, t k ≠ ⊥) :
    {p : (Fin m → ℝ) × (Fin n → ℝ) | ∃ t, P t ∧
      (∀ i, (⨆ k, t k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
      (∀ j, (p.2 j : WithBot ℝ) ≤ ⨆ k, t k + ((A k).2 j : WithBot ℝ))} =
    {p | ∃ t, P t ∧ (∀ i, (p.1 i : WithBot ℝ) = ⨆ k, t k + ((A k).1 i : WithBot ℝ)) ∧
      (∀ j, (p.2 j : WithBot ℝ) = ⨆ k, t k + ((A k).2 j : WithBot ℝ))} +
      freeDisposalCone m n := by
  ext ⟨x, y⟩; simp only [Set.mem_add, mem_freeDisposalCone_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨t, ht, hle, hge⟩; have htne := hP t ht
    refine ⟨(fun i ↦ botVal (⨆ k, t k + ((A k).1 i : WithBot ℝ)),
      fun j ↦ botVal (⨆ k, t k + ((A k).2 j : WithBot ℝ))), ⟨t, ht,
      fun i ↦ coe_botVal (iSup_withBot_ne_bot htne _),
      fun j ↦ coe_botVal (iSup_withBot_ne_bot htne _)⟩, (x - _, y - _), ⟨fun i ↦
      sub_nonneg.mpr (WithBot.coe_le_coe.mp ((coe_botVal (iSup_withBot_ne_bot htne _)).trans_le
        (hle i))), fun j ↦ sub_nonpos.mpr (WithBot.coe_le_coe.mp ((hge j).trans_eq
        (coe_botVal (iSup_withBot_ne_bot htne _)).symm))⟩, by ext i <;> simp⟩
  · rintro ⟨⟨q1, q2⟩, ⟨t, ht, hq1, hq2⟩, ⟨k1, k2⟩, ⟨hk1, hk2⟩, heq⟩
    refine ⟨t, ht, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h1 := congr_fun (congrArg Prod.fst heq) i; simp only [Prod.fst_add, Pi.add_apply] at h1
      rw [← hq1 i, WithBot.coe_le_coe]; linarith [hk1 i]
    · have h2 := congr_fun (congrArg Prod.snd heq) j; simp only [Prod.snd_add, Pi.add_apply] at h2
      rw [← hq2 j, WithBot.coe_le_coe]; linarith [hk2 j]
private lemma top_hull_eq_add_cone {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    {P : (Fin l → WithTop ℝ) → Prop} (hP : ∀ t, P t → ∃ k, t k ≠ ⊤) :
    {p : (Fin m → ℝ) × (Fin n → ℝ) | ∃ t, P t ∧
      (∀ i, (⨅ k, t k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
      (∀ j, (p.2 j : WithTop ℝ) ≤ ⨅ k, t k + ((A k).2 j : WithTop ℝ))} =
    {p | ∃ t, P t ∧ (∀ i, (p.1 i : WithTop ℝ) = ⨅ k, t k + ((A k).1 i : WithTop ℝ)) ∧
      (∀ j, (p.2 j : WithTop ℝ) = ⨅ k, t k + ((A k).2 j : WithTop ℝ))} +
      freeDisposalCone m n := by
  ext ⟨x, y⟩; simp only [Set.mem_add, mem_freeDisposalCone_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨t, ht, hle, hge⟩; have htne := hP t ht
    refine ⟨(fun i ↦ topVal (⨅ k, t k + ((A k).1 i : WithTop ℝ)),
      fun j ↦ topVal (⨅ k, t k + ((A k).2 j : WithTop ℝ))), ⟨t, ht,
      fun i ↦ coe_topVal (iInf_withTop_ne_top htne _),
      fun j ↦ coe_topVal (iInf_withTop_ne_top htne _)⟩, (x - _, y - _), ⟨fun i ↦
      sub_nonneg.mpr (WithTop.coe_le_coe.mp ((coe_topVal (iInf_withTop_ne_top htne _)).trans_le
        (hle i))), fun j ↦ sub_nonpos.mpr (WithTop.coe_le_coe.mp ((hge j).trans_eq
        (coe_topVal (iInf_withTop_ne_top htne _)).symm))⟩, by ext i <;> simp⟩
  · rintro ⟨⟨q1, q2⟩, ⟨t, ht, hq1, hq2⟩, ⟨k1, k2⟩, ⟨hk1, hk2⟩, heq⟩
    refine ⟨t, ht, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h1 := congr_fun (congrArg Prod.fst heq) i; simp only [Prod.fst_add, Pi.add_apply] at h1
      rw [← hq1 i, WithTop.coe_le_coe]; linarith [hk1 i]
    · have h2 := congr_fun (congrArg Prod.snd heq) j; simp only [Prod.snd_add, Pi.add_apply] at h2
      rw [← hq2 j, WithTop.coe_le_coe]; linarith [hk2 j]

/-- Hull-plus-cone representation $T_{\mathbb{Q}_\infty, V}(A) =
(Co^{\sigma_\infty}(A) + K) \cap \mathbb{R}_+^{m+n}$. -/
theorem tropVRSTechMax_eq_hull_add_cone {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    tropVRSTechMax A = (tropProdConvexHullMax A + freeDisposalCone m n) ∩
      (nonnegOrthant m ×ˢ nonnegOrthant n) :=
  congrArg (· ∩ (nonnegOrthant m ×ˢ nonnegOrthant n)) (bot_hull_eq_add_cone A fun t ht ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hl; · exact absurd ht (by simp)
    have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
    obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := t); exact ⟨k₀, by simp [hk₀.trans ht]⟩)
/-- Hull-plus-cone representation $T_{\mathbb{Q}_\infty, C}(A) =
(Cc^{\sigma_\infty}(A) + K) \cap \mathbb{R}_+^{m+n}$. -/
theorem tropCRSTechMax_eq_hull_add_cone {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    tropCRSTechMax A = (tropProdCanonicalHullMax A + freeDisposalCone m n) ∩
      (nonnegOrthant m ×ˢ nonnegOrthant n) :=
  congrArg (· ∩ (nonnegOrthant m ×ˢ nonnegOrthant n)) (bot_hull_eq_add_cone A fun _ h ↦ h)
/-- Hull-plus-cone representation $T_{\mathbb{Q}_{-\infty}, V}(A) =
(Co^{\sigma_{-\infty}}(A) + K) \cap \mathbb{R}_+^{m+n}$. -/
theorem tropVRSTechMin_eq_hull_add_cone {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    tropVRSTechMin A = (tropProdConvexHullMin A + freeDisposalCone m n) ∩
      (nonnegOrthant m ×ˢ nonnegOrthant n) :=
  congrArg (· ∩ (nonnegOrthant m ×ˢ nonnegOrthant n)) (top_hull_eq_add_cone A fun t ht ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hl; · exact absurd ht (by simp)
    have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
    obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := t); exact ⟨k₀, by simp [hk₀.trans ht]⟩)
/-- Hull-plus-cone representation $T_{\mathbb{Q}_{-\infty}, C}(A) =
(Cc^{\sigma_{-\infty}}(A) + K) \cap \mathbb{R}_+^{m+n}$. -/
theorem tropCRSTechMin_eq_hull_add_cone {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    tropCRSTechMin A = (tropProdCanonicalHullMin A + freeDisposalCone m n) ∩
      (nonnegOrthant m ×ˢ nonnegOrthant n) :=
  congrArg (· ∩ (nonnegOrthant m ×ˢ nonnegOrthant n)) (top_hull_eq_add_cone A fun _ h ↦ h)

private lemma isCompact_maxPlusConvexHull {l d : ℕ} (hl : 0 < l) (A : Fin l → Fin d → ℝ) :
    IsCompact (maxPlusConvexHull A) := by
  rw [maxPlusConvexHull_eq_log_bConvexHull_exp hl]
  refine (isCompact_bConvexHull hl (expMat A)).image_of_continuousOn fun y hy ↦
    continuousWithinAt_pi.mpr fun i ↦ ?_
  have hy_pos : 0 < y i := by
    have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
    obtain ⟨t, _, ⟨k₀, hk₀⟩, hyi⟩ := (mem_bConvexHull_iff_exists_eq_one hl (expMat A)).mp hy
    have hge : expMat A k₀ i ≤ ⨆ k, t k * expMat A k i := by
      simpa [hk₀] using le_ciSup (Set.finite_range fun k ↦ t k * expMat A k i).bddAbove k₀
    exact lt_of_lt_of_le (Real.exp_pos _) (hyi i ▸ hge)
  exact ((continuous_apply i).continuousAt (x := y)).log hy_pos.ne' |>.continuousWithinAt

private lemma isCompact_minPlusConvexHull {l d : ℕ} (hl : 0 < l) (A : Fin l → Fin d → ℝ) :
    IsCompact (minPlusConvexHull A) := by
  rw [minPlusConvexHull_eq_log_invBConvexHull_exp hl]
  refine (isCompact_invBConvexHull hl fun _ _ ↦ Real.exp_pos _).image_of_continuousOn
    fun y hy ↦ continuousWithinAt_pi.mpr fun i ↦ ?_
  have hy_pos : 0 < y i := by
    have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
    obtain ⟨s, hs1, _, hyi⟩ := hy
    obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ s k * expMat A k i)
    have hk₁' : (⨅ k, s k * (fun k' i' ↦ Real.exp (A k' i')) k i) = s k₁ * Real.exp (A k₁ i) := by
      simpa [expMat_apply_local] using hk₁.symm
    rw [hyi i, hk₁']
    exact mul_pos (zero_lt_one.trans_le (hs1 k₁)) (Real.exp_pos _)
  exact ((continuous_apply i).continuousAt (x := y)).log hy_pos.ne' |>.continuousWithinAt

/-- $T_{\mathbb{Q}_\infty, V}(A)$ is closed (T1). -/
theorem isClosedTech_tropVRSTechMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsClosedTech (tropVRSTechMax A) := by
  rw [isClosedTech_def, tropVRSTechMax_eq_hull_add_cone]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have he : tropProdConvexHullMax A = ∅ := by ext p; rcases p; simp [tropProdConvexHullMax]
    rw [he, Set.empty_add, Set.empty_inter]; exact isClosed_empty
  · have hcomp : IsCompact (tropProdConvexHullMax A) := by
      rw [tropProdConvexHullMax_eq_preimage_maxPlus]
      exact (prodJoinHomeo m n).isCompact_preimage.mpr (isCompact_maxPlusConvexHull hl _)
    exact ((isClosed_freeDisposalCone m n).add_left_of_isCompact hcomp).inter
      ((isClosed_nonnegOrthant m).prod (isClosed_nonnegOrthant n))

/-- $T_{\mathbb{Q}_{-\infty}, V}(A)$ is closed (T1). -/
theorem isClosedTech_tropVRSTechMin {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsClosedTech (tropVRSTechMin A) := by
  rw [isClosedTech_def, tropVRSTechMin_eq_hull_add_cone]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have he : tropProdConvexHullMin A = ∅ := by ext p; rcases p; simp [tropProdConvexHullMin]
    rw [he, Set.empty_add, Set.empty_inter]; exact isClosed_empty
  · have hcomp : IsCompact (tropProdConvexHullMin A) := by
      rw [tropProdConvexHullMin_eq_preimage_minPlus]
      exact (prodJoinHomeo m n).isCompact_preimage.mpr (isCompact_minPlusConvexHull hl _)
    exact ((isClosed_freeDisposalCone m n).add_left_of_isCompact hcomp).inter
      ((isClosed_nonnegOrthant m).prod (isClosed_nonnegOrthant n))

private lemma mem_tropCRSHullMax_iff_real {l m n : ℕ} (hl : 0 < l) (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    p ∈ tropCRSHullMax A ↔
      ∀ j : Fin n, p.2 j ≤ ⨆ k : Fin l, (⨅ i : Fin m, p.1 i - (A k).1 i) + (A k).2 j := by
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  constructor
  · rintro ⟨t, _, hle, hge⟩ j
    have htk_le : ∀ k, t k ≤ ((⨅ i : Fin m, p.1 i - (A k).1 i : ℝ) : WithBot ℝ) := fun k ↦ by
      cases hk : t k using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe r =>
        rw [WithBot.coe_le_coe]; refine le_ciInf fun i ↦ ?_
        have hi := (le_ciSup (Set.finite_range fun k' ↦ t k' + ((A k').1 i : WithBot ℝ)).bddAbove
          k).trans (hle i)
        rw [hk, ← WithBot.coe_add, WithBot.coe_le_coe] at hi; linarith
    have hgj : (p.2 j : WithBot ℝ) ≤
        ((⨆ k : Fin l, (⨅ i : Fin m, p.1 i - (A k).1 i) + (A k).2 j : ℝ) : WithBot ℝ) := by
      rw [coe_ciSup_fin_withBot hl]
      refine (hge j).trans (ciSup_le fun k ↦ (add_le_add_left (htk_le k) _).trans ?_)
      rw [← WithBot.coe_add]
      exact le_ciSup (Set.finite_range fun k' : Fin l ↦
        (((⨅ i : Fin m, p.1 i - (A k').1 i) + (A k').2 j : ℝ) : WithBot ℝ)).bddAbove k
    exact WithBot.coe_le_coe.mp hgj
  · intro hge
    let t : Fin l → WithBot ℝ := fun k ↦ ((⨅ i : Fin m, p.1 i - (A k).1 i : ℝ) : WithBot ℝ)
    refine ⟨t, ⟨⟨0, hl⟩, WithBot.coe_ne_bot⟩, fun i ↦ ciSup_le fun k ↦ ?_, fun j ↦ ?_⟩
    · rw [← WithBot.coe_add, WithBot.coe_le_coe]
      linarith [ciInf_le (Set.finite_range fun i' : Fin m ↦ p.1 i' - (A k).1 i').bddBelow i]
    · simp_rw [t, ← WithBot.coe_add, ← coe_ciSup_fin_withBot hl, WithBot.coe_le_coe]; exact hge j

private lemma continuous_iSup_fin_succ :
    ∀ {d : ℕ}, Continuous (fun f : Fin (d + 1) → ℝ ↦ ⨆ k, f k)
  | 0 => by simpa [ciSup_unique] using continuous_apply 0
  | d + 1 => by
    have hrew : (fun f : Fin (d + 2) → ℝ ↦ ⨆ k, f k) =
        fun f ↦ max (f 0) (⨆ k : Fin (d + 1), f k.succ) := funext fun f ↦ le_antisymm
      (ciSup_le (Fin.cases (le_max_left _ _) fun k ↦ (le_ciSup
        (Set.finite_range fun j : Fin (d + 1) ↦ f j.succ).bddAbove k).trans (le_max_right _ _)))
      (max_le (le_ciSup (Set.finite_range f).bddAbove 0)
        (ciSup_le fun k ↦ le_ciSup (Set.finite_range f).bddAbove k.succ))
    rw [hrew]; exact (continuous_apply 0).max
      (continuous_iSup_fin_succ.comp (continuous_pi fun k ↦ continuous_apply k.succ))

private lemma continuous_iSup_pos {d : ℕ} (hd : 0 < d) :
    Continuous (fun f : Fin d → ℝ ↦ ⨆ k, f k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'; exact continuous_iSup_fin_succ

private lemma continuous_iInf_pos {d : ℕ} (hd : 0 < d) :
    Continuous (fun f : Fin d → ℝ ↦ ⨅ k, f k) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hrew : (fun f : Fin d → ℝ ↦ ⨅ k, f k) = fun f ↦ -(⨆ k, -f k) := funext fun f ↦
    le_antisymm (le_neg.mp (ciSup_le fun k ↦ neg_le_neg (ciInf_le
      (Set.finite_range f).bddBelow k))) (le_ciInf fun k ↦ neg_le.mp (le_ciSup
      (Set.finite_range fun k' ↦ -f k').bddAbove k))
  rw [hrew]; exact ((continuous_iSup_pos hd).comp
    (continuous_pi fun k ↦ (continuous_apply k).neg)).neg

private lemma isClosed_tropCRSHullMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsClosed (tropCRSHullMax A) := by
  classical
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have : tropCRSHullMax A = ∅ := by ext p; simp [tropCRSHullMax]
    rw [this]; exact isClosed_empty
  let k₀ : Fin l := ⟨0, hl⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : tropCRSHullMax A = Set.univ := Set.eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨fun k ↦ if k = k₀ then 0 else ⊥, ⟨k₀, by simp⟩,
          fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
      · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
        refine ⟨fun k ↦ if k = k₀ then ((⨆ j : Fin n, y j - (A k₀).2 j : ℝ) : WithBot ℝ) else ⊥,
          ⟨k₀, by simp⟩, fun i ↦ Fin.elim0 i, fun j ↦ le_ciSup_of_le (Set.finite_range _).bddAbove
            k₀ ?_⟩
        simp only [↓reduceIte, ← WithBot.coe_add, WithBot.coe_le_coe]
        linarith [le_ciSup (Set.finite_range fun j' : Fin n ↦ y j' - (A k₀).2 j').bddAbove j]
    rw [this]; exact isClosed_univ
  have heq : tropCRSHullMax A = ⋂ j : Fin n, {p : (Fin m → ℝ) × (Fin n → ℝ) |
      p.2 j ≤ ⨆ k : Fin l, (⨅ i : Fin m, p.1 i - (A k).1 i) + (A k).2 j} := by
    ext p; simp [mem_tropCRSHullMax_iff_real hl hm]
  rw [heq]; refine isClosed_iInter fun j ↦ isClosed_le ((continuous_apply j).comp continuous_snd) ?_
  exact (continuous_iSup_pos hl).comp (continuous_pi fun k ↦
    ((continuous_iInf_pos hm).comp (continuous_pi fun i ↦
      ((continuous_apply i).comp continuous_fst).sub continuous_const)).add continuous_const)

/-- $T_{\mathbb{Q}_\infty, C}(A)$ is closed (T1). -/
theorem isClosedTech_tropCRSTechMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsClosedTech (tropCRSTechMax A) :=
  (isClosed_tropCRSHullMax A).inter ((isClosed_nonnegOrthant m).prod (isClosed_nonnegOrthant n))

/-- $T_{\mathbb{Q}_{-\infty}, C}(A)$ is closed (T1). -/
theorem isClosedTech_tropCRSTechMin {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsClosedTech (tropCRSTechMin A) := by
  have heq : tropCRSHullMin A = (negSwapHomeo m n) ⁻¹' tropCRSHullMax (negSwapData A) := by
    ext ⟨x, y⟩; exact mem_tropCRSHullMin_iff_negSwap
  exact (heq ▸ (isClosed_tropCRSHullMax (negSwapData A)).preimage
    (negSwapHomeo m n).continuous).inter
    ((isClosed_nonnegOrthant m).prod (isClosed_nonnegOrthant n))

private lemma isBoundedTech_of_output_bound {m n : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant n)
    (hbound : ∀ z ∈ T, ∃ B : ℝ, 0 ≤ B ∧ ∀ w ∈ T, z - w ∈ freeDisposalCone m n → ∀ j, w.2 j ≤ B) :
    IsBoundedTech T := by
  intro z hz; obtain ⟨B, _, hBw⟩ := hbound z hz
  let R : ℝ := max (dist z.1 0) B
  have hR : 0 ≤ R := le_trans dist_nonneg (le_max_left _ _)
  refine (Metric.isBounded_closedBall (x := (0 : (Fin m → ℝ) × (Fin n → ℝ)))
    (r := R)).subset fun w ⟨hw, hzw⟩ ↦ ?_
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
  refine ⟨dist_pi_zero_le_nonneg_trop hR (hT hw).1 fun i ↦ ?_,
    dist_pi_zero_le_nonneg_trop hR (hT hw).2 fun j ↦ (hBw w hw hzw j).trans (le_max_right _ _)⟩
  have hdz : |z.1 i| ≤ dist z.1 0 := by simpa [Real.dist_eq] using dist_le_pi_dist z.1 0 i
  exact (sub_nonneg.mp (hzw.1 i)).trans ((le_abs_self _).trans (hdz.trans (le_max_left _ _)))

private lemma abs_entry_le_sum {n : ℕ} (v : Fin n → ℝ) (j : Fin n) : v j ≤ ∑ j' : Fin n, |v j'| :=
  (le_abs_self _).trans (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (v j')) (Finset.mem_univ j))
private lemma abs_entry_le_double_sum {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (k : Fin l) (j : Fin n) : (A k).2 j ≤ ∑ k' : Fin l, ∑ j' : Fin n, |(A k').2 j'| :=
  (abs_entry_le_sum (A k).2 j).trans (Finset.single_le_sum (fun k' _ ↦
    Finset.sum_nonneg fun j' _ ↦ abs_nonneg ((A k').2 j')) (Finset.mem_univ k))

/-- $T_{\mathbb{Q}_\infty, V}(A)$ satisfies boundedness (T2). -/
theorem isBoundedTech_tropVRSTechMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsBoundedTech (tropVRSTechMax A) := by
  refine isBoundedTech_of_output_bound (fun _ hp ↦ hp.2) fun z _ ↦
    ⟨∑ k : Fin l, ∑ j : Fin n, |(A k).2 j|,
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
      fun w ⟨⟨t, ht0, _, hge⟩, _⟩ _ j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl; · exact absurd ht0 (by simp)
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  exact WithBot.coe_le_coe.mp ((hge j).trans (ciSup_le fun k ↦ (add_le_add_left
    (ht0 ▸ le_ciSup (Set.finite_range t).bddAbove k) _).trans
    (by simpa using WithBot.coe_le_coe.mpr (abs_entry_le_double_sum A k j))))

/-- $T_{\mathbb{Q}_{-\infty}, V}(A)$ satisfies boundedness (T2). -/
theorem isBoundedTech_tropVRSTechMin {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsBoundedTech (tropVRSTechMin A) := by
  refine isBoundedTech_of_output_bound (fun _ hp ↦ hp.2) fun z _ ↦
    ⟨∑ k : Fin l, ∑ j : Fin n, |(A k).2 j|,
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
      fun w ⟨⟨t, ht0, _, hge⟩, _⟩ _ j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl; · exact absurd ht0 (by simp)
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := t)
  exact WithTop.coe_le_coe.mp ((hge j).trans ((ciInf_le (Set.finite_range
    fun k ↦ t k + ((A k).2 j : WithTop ℝ)).bddBelow k₀).trans
    (by simpa [hk₀.trans ht0] using WithTop.coe_le_coe.mpr (abs_entry_le_double_sum A k₀ j))))

/-- For $1 \le m$, $T_{\mathbb{Q}_\infty, C}(A)$ satisfies boundedness (T2). -/
theorem isBoundedTech_tropCRSTechMax {l m n : ℕ} (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsBoundedTech (tropCRSTechMax A) := by
  refine isBoundedTech_of_output_bound (fun _ hp ↦ hp.2) fun z hz ↦ ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exfalso; obtain ⟨⟨_, ⟨k, _⟩, _⟩, _⟩ := hz; exact Fin.elim0 k
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl; let i₀ : Fin m := ⟨0, hm⟩
  let M : ℝ := max 0 (⨆ k : Fin l, z.1 i₀ - (A k).1 i₀ + ∑ j : Fin n, |(A k).2 j|)
  refine ⟨M, le_max_left _ _, fun w hw hzw j ↦ ?_⟩
  have hwz : w.1 i₀ ≤ z.1 i₀ := sub_nonneg.mp (hzw.1 i₀)
  refine (((mem_tropCRSHullMax_iff_real hl hm A w).mp hw.1 j).trans (ciSup_le fun k ↦ ?_)).trans
    (le_max_right _ _)
  have hi : (⨅ i : Fin m, w.1 i - (A k).1 i) ≤ z.1 i₀ - (A k).1 i₀ :=
    (ciInf_le (Set.finite_range fun i : Fin m ↦ w.1 i - (A k).1 i).bddBelow i₀).trans
      (sub_le_sub_right hwz _)
  exact (add_le_add hi (abs_entry_le_sum (A k).2 j)).trans (le_ciSup (Set.finite_range
    fun k' : Fin l ↦ z.1 i₀ - (A k').1 i₀ + ∑ j' : Fin n, |(A k').2 j'|).bddAbove k)

/-- For $1 \le m$, $T_{\mathbb{Q}_{-\infty}, C}(A)$ satisfies boundedness (T2). -/
theorem isBoundedTech_tropCRSTechMin {l m n : ℕ} (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsBoundedTech (tropCRSTechMin A) := by
  refine isBoundedTech_of_output_bound (fun _ hp ↦ hp.2) fun z hz ↦ ?_
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exfalso; obtain ⟨⟨_, ⟨k, _⟩, _⟩, _⟩ := hz; exact Fin.elim0 k
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl; let i₀ : Fin m := ⟨0, hm⟩
  let M : ℝ := max 0 (⨆ k : Fin l, z.1 i₀ - (A k).1 i₀ + ∑ j : Fin n, |(A k).2 j|)
  refine ⟨M, le_max_left _ _, fun w ⟨⟨t, _, hle, hge⟩, _⟩ hzw j ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ t k + ((A k).1 i₀ : WithTop ℝ))
  have hle₁ : t k₁ + ((A k₁).1 i₀ : WithTop ℝ) ≤ (w.1 i₀ : WithTop ℝ) := hk₁.trans_le (hle i₀)
  have hk₁_ne : t k₁ ≠ ⊤ := fun htop ↦ WithTop.top_ne_coe
    (by have := hle₁; rw [htop, WithTop.top_add] at this; exact (le_antisymm le_top this).symm)
  lift t k₁ to ℝ using hk₁_ne with r hr
  rw [← WithTop.coe_add, WithTop.coe_le_coe] at hle₁
  have hwz : w.1 i₀ ≤ z.1 i₀ := sub_nonneg.mp (hzw.1 i₀)
  have hgej := (hge j).trans (ciInf_le
    (Set.finite_range fun k ↦ t k + ((A k).2 j : WithTop ℝ)).bddBelow k₁)
  rw [← hr, ← WithTop.coe_add, WithTop.coe_le_coe] at hgej
  exact (hgej.trans (by linarith [abs_entry_le_sum (A k₁).2 j])).trans ((le_ciSup (Set.finite_range
    fun k : Fin l ↦ z.1 i₀ - (A k).1 i₀ + ∑ j' : Fin n, |(A k).2 j'|).bddAbove k₁).trans
    (le_max_right _ _))

/-- $T_{\mathbb{Q}_\infty, V}(A)$ satisfies free disposability (T3). -/
theorem isStronglyDisposable_tropVRSTechMax {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsStronglyDisposable (tropVRSTechMax A) :=
  tropVRSTechMax_eq_hull_add_cone A ▸ isStronglyDisposable_add_cone_inter_trop _
/-- $T_{\mathbb{Q}_\infty, C}(A)$ satisfies free disposability (T3). -/
theorem isStronglyDisposable_tropCRSTechMax {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsStronglyDisposable (tropCRSTechMax A) :=
  tropCRSTechMax_eq_hull_add_cone A ▸ isStronglyDisposable_add_cone_inter_trop _
/-- $T_{\mathbb{Q}_{-\infty}, V}(A)$ satisfies free disposability (T3). -/
theorem isStronglyDisposable_tropVRSTechMin {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsStronglyDisposable (tropVRSTechMin A) :=
  tropVRSTechMin_eq_hull_add_cone A ▸ isStronglyDisposable_add_cone_inter_trop _
/-- $T_{\mathbb{Q}_{-\infty}, C}(A)$ satisfies free disposability (T3). -/
theorem isStronglyDisposable_tropCRSTechMin {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsStronglyDisposable (tropCRSTechMin A) :=
  tropCRSTechMin_eq_hull_add_cone A ▸ isStronglyDisposable_add_cone_inter_trop _

/-- $T_{\mathbb{Q}_\infty, V}(A)$ is a valid production technology (`IsProductionTech`). -/
theorem isProductionTech_tropVRSTechMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsProductionTech (tropVRSTechMax A) :=
  ⟨fun _ h ↦ h.2, isClosedTech_tropVRSTechMax A, isBoundedTech_tropVRSTechMax A,
    isStronglyDisposable_tropVRSTechMax A⟩
/-- For $1 \le m$, $T_{\mathbb{Q}_\infty, C}(A)$ is a valid production technology. -/
theorem isProductionTech_tropCRSTechMax {l m n : ℕ} (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsProductionTech (tropCRSTechMax A) :=
  ⟨fun _ h ↦ h.2, isClosedTech_tropCRSTechMax A, isBoundedTech_tropCRSTechMax hm A,
    isStronglyDisposable_tropCRSTechMax A⟩
/-- $T_{\mathbb{Q}_{-\infty}, V}(A)$ is a valid production technology (`IsProductionTech`). -/
theorem isProductionTech_tropVRSTechMin {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsProductionTech (tropVRSTechMin A) :=
  ⟨fun _ h ↦ h.2, isClosedTech_tropVRSTechMin A, isBoundedTech_tropVRSTechMin A,
    isStronglyDisposable_tropVRSTechMin A⟩
/-- For $1 \le m$, $T_{\mathbb{Q}_{-\infty}, C}(A)$ is a valid production technology. -/
theorem isProductionTech_tropCRSTechMin {l m n : ℕ} (hm : 1 ≤ m)
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsProductionTech (tropCRSTechMin A) :=
  ⟨fun _ h ↦ h.2, isClosedTech_tropCRSTechMin A, isBoundedTech_tropCRSTechMin hm A,
    isStronglyDisposable_tropCRSTechMin A⟩

/-- $T_{\mathbb{Q}_\infty, C}(A)$ satisfies graph translation homotheticity (T4). -/
theorem isGraphTransHomothetic_tropCRSTechMax {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsGraphTransHomothetic (tropCRSTechMax A) := by
  rintro delta x y ⟨⟨t, ⟨k₀, hk₀⟩, hle, hge⟩, _⟩ hx' hy'
  have : Nonempty (Fin l) := ⟨k₀⟩
  have hk₀' : t k₀ + (delta : WithBot ℝ) ≠ ⊥ := by
    cases htk : t k₀ using WithBot.recBotCoe with
    | bot => exact absurd htk hk₀ | coe r => simp [← WithBot.coe_add]
  refine ⟨⟨fun k ↦ t k + (delta : WithBot ℝ), ⟨k₀, hk₀'⟩, fun i ↦ ciSup_le fun k ↦ ?_,
    fun j ↦ ?_⟩, hx', hy'⟩
  · have hik := add_le_add_left ((le_ciSup (Set.finite_range
      fun k' ↦ t k' + ((A k').1 i : WithBot ℝ)).bddAbove k).trans (hle i)) (delta : WithBot ℝ)
    dsimp only; rw [WithBot.coe_add]
    rwa [add_assoc (t k), add_comm ((A k).1 i : WithBot ℝ) (delta : WithBot ℝ), ← add_assoc] at hik
  · obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ t k + ((A k).2 j : WithBot ℝ))
    have hj := add_le_add_left ((hge j).trans_eq hk₁.symm) (delta : WithBot ℝ)
    dsimp only; rw [WithBot.coe_add] at ⊢
    rw [add_assoc (t k₁), add_comm ((A k₁).2 j : WithBot ℝ) (delta : WithBot ℝ), ← add_assoc] at hj
    exact hj.trans (le_ciSup (Set.finite_range
      fun k' ↦ t k' + (delta : WithBot ℝ) + ((A k').2 j : WithBot ℝ)).bddAbove k₁)

/-- $T_{\mathbb{Q}_{-\infty}, C}(A)$ satisfies graph translation homotheticity (T4). -/
theorem isGraphTransHomothetic_tropCRSTechMin {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsGraphTransHomothetic (tropCRSTechMin A) := by
  rintro delta x y ⟨⟨t, ⟨k₀, hk₀⟩, hle, hge⟩, _⟩ hx' hy'
  have : Nonempty (Fin l) := ⟨k₀⟩
  have hk₀' : t k₀ + (delta : WithTop ℝ) ≠ ⊤ := by
    cases htk : t k₀ using WithTop.recTopCoe with
    | top => exact absurd htk hk₀ | coe r => simp [← WithTop.coe_add]
  refine ⟨⟨fun k ↦ t k + (delta : WithTop ℝ), ⟨k₀, hk₀'⟩, fun i ↦ ?_,
    fun j ↦ le_ciInf fun k ↦ ?_⟩, hx', hy'⟩
  · obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ t k + ((A k).1 i : WithTop ℝ))
    have hi := add_le_add_left (hk₁.trans_le (hle i)) (delta : WithTop ℝ)
    dsimp only; rw [WithTop.coe_add]
    rw [add_assoc (t k₁), add_comm ((A k₁).1 i : WithTop ℝ) (delta : WithTop ℝ), ← add_assoc] at hi
    exact (ciInf_le (Set.finite_range
      fun k' ↦ t k' + (delta : WithTop ℝ) + ((A k').1 i : WithTop ℝ)).bddBelow k₁).trans hi
  · have hjk := add_le_add_left ((hge j).trans (ciInf_le (Set.finite_range
      fun k' ↦ t k' + ((A k').2 j : WithTop ℝ)).bddBelow k)) (delta : WithTop ℝ)
    dsimp only; rw [WithTop.coe_add]
    rwa [add_assoc (t k), add_comm ((A k).2 j : WithTop ℝ) (delta : WithTop ℝ), ← add_assoc] at hjk

private lemma isMaxPlusConvex_tropMax_aux {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    {P : (Fin l → WithBot ℝ) → Prop} (hP0 : l = 0 → ∀ a, ¬P a)
    (hP : ∀ s t : ℝ, s ≤ 0 → t ≤ 0 → max s t = 0 → ∀ a b : Fin l → WithBot ℝ, P a → P b →
      P (fun k ↦ max ((s : WithBot ℝ) + a k) ((t : WithBot ℝ) + b k))) :
    IsMaxPlusConvex ((prodJoinHomeo m n) '' ({p | ∃ a : Fin l → WithBot ℝ, P a ∧
      (∀ i, (⨆ k, a k + ((A k).1 i : WithBot ℝ)) ≤ (p.1 i : WithBot ℝ)) ∧
      (∀ j, (p.2 j : WithBot ℝ) ≤ ⨆ k, a k + ((A k).2 j : WithBot ℝ))} ∩
      (nonnegOrthant m ×ˢ nonnegOrthant n))) := by
  rintro _ ⟨⟨x₁, y₁⟩, ⟨⟨a, ha, hlea, hgea⟩, hx₁, hy₁⟩, rfl⟩
    _ ⟨⟨x₂, y₂⟩, ⟨⟨b, hb, hleb, hgeb⟩, hx₂, hy₂⟩, rfl⟩ s t hs ht hst
  rcases Nat.eq_zero_or_pos l with rfl | hl; · exact absurd ha (hP0 rfl a)
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  have hnn : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → 0 ≤ max (s + u) (t + v) := fun hu hv ↦ by
    rcases max_eq_iff.mp hst with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact le_max_of_le_left (by simpa using hu)
    · exact le_max_of_le_right (by simpa using hv)
  refine ⟨(fun i ↦ max (s + x₁ i) (t + x₂ i), fun j ↦ max (s + y₁ j) (t + y₂ j)),
    ⟨⟨fun k ↦ max ((s : WithBot ℝ) + a k) ((t : WithBot ℝ) + b k), hP s t hs ht hst a b ha hb,
      fun i ↦ ciSup_le fun k ↦ ?_, fun j ↦ ?_⟩,
      fun i ↦ hnn (hx₁ i) (hx₂ i), fun j ↦ hnn (hy₁ j) (hy₂ j)⟩,
    by ext q; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q <;>
      simp [prodJoinHomeo_apply_local]⟩
  · have hstep : ∀ {c : Fin l → WithBot ℝ} {u r : ℝ},
        (⨆ k', c k' + ((A k').1 i : WithBot ℝ)) ≤ (u : WithBot ℝ) →
        (r : WithBot ℝ) + c k + ((A k).1 i : WithBot ℝ) ≤ ((r + u : ℝ) : WithBot ℝ) := by
      intro c u r hle; have hik := add_le_add_right ((le_ciSup (Set.finite_range
        fun k' ↦ c k' + ((A k').1 i : WithBot ℝ)).bddAbove k).trans hle) (r : WithBot ℝ)
      rw [← add_assoc, ← WithBot.coe_add] at hik; exact hik
    dsimp only; rcases le_total ((s : WithBot ℝ) + a k) ((t : WithBot ℝ) + b k) with h | h
    · rw [max_eq_right h]; exact (hstep (hleb i)).trans (WithBot.coe_le_coe.mpr (le_max_right _ _))
    · rw [max_eq_left h]; exact (hstep (hlea i)).trans (WithBot.coe_le_coe.mpr (le_max_left _ _))
  · obtain ⟨k₁, hk₁⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ a k + ((A k).2 j : WithBot ℝ))
    obtain ⟨k₂, hk₂⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ b k + ((A k).2 j : WithBot ℝ))
    have hstep : ∀ {c : Fin l → WithBot ℝ} {y r : ℝ} {k' : Fin l}
        (hy : (y : WithBot ℝ) ≤ c k' + ((A k').2 j : WithBot ℝ))
        (hc : (r : WithBot ℝ) + c k' ≤ max ((s : WithBot ℝ) + a k') ((t : WithBot ℝ) + b k')),
        ((r + y : ℝ) : WithBot ℝ) ≤
          ⨆ k, max ((s : WithBot ℝ) + a k) ((t : WithBot ℝ) + b k) + ((A k).2 j : WithBot ℝ) := by
      intro c y r k' hy hc; have hik := add_le_add_right hy (r : WithBot ℝ)
      rw [← add_assoc] at hik; rw [WithBot.coe_add]
      exact (hik.trans (add_le_add_left hc _)).trans (le_ciSup (Set.finite_range fun k ↦
        max ((s : WithBot ℝ) + a k) ((t : WithBot ℝ) + b k) + ((A k).2 j : WithBot ℝ)).bddAbove k')
    dsimp only; rcases le_total (s + y₁ j) (t + y₂ j) with h | h
    · rw [max_eq_right h]; exact hstep ((hgeb j).trans_eq hk₂.symm) (le_max_right _ _)
    · rw [max_eq_left h]; exact hstep ((hgea j).trans_eq hk₁.symm) (le_max_left _ _)
private lemma isMinPlusConvex_tropMin_aux {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    {P : (Fin l → WithTop ℝ) → Prop} (hP0 : l = 0 → ∀ a, ¬P a)
    (hP : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → min s t = 0 → ∀ a b : Fin l → WithTop ℝ, P a → P b →
      P (fun k ↦ min ((s : WithTop ℝ) + a k) ((t : WithTop ℝ) + b k))) :
    IsMinPlusConvex ((prodJoinHomeo m n) '' ({p | ∃ a : Fin l → WithTop ℝ, P a ∧
      (∀ i, (⨅ k, a k + ((A k).1 i : WithTop ℝ)) ≤ (p.1 i : WithTop ℝ)) ∧
      (∀ j, (p.2 j : WithTop ℝ) ≤ ⨅ k, a k + ((A k).2 j : WithTop ℝ))} ∩
      (nonnegOrthant m ×ˢ nonnegOrthant n))) := by
  rintro _ ⟨⟨x₁, y₁⟩, ⟨⟨a, ha, hlea, hgea⟩, hx₁, hy₁⟩, rfl⟩
    _ ⟨⟨x₂, y₂⟩, ⟨⟨b, hb, hleb, hgeb⟩, hx₂, hy₂⟩, rfl⟩ s t hs ht hst
  rcases Nat.eq_zero_or_pos l with rfl | hl; · exact absurd ha (hP0 rfl a)
  have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
  refine ⟨(fun i ↦ min (s + x₁ i) (t + x₂ i), fun j ↦ min (s + y₁ j) (t + y₂ j)),
    ⟨⟨fun k ↦ min ((s : WithTop ℝ) + a k) ((t : WithTop ℝ) + b k), hP s t hs ht hst a b ha hb,
      fun i ↦ ?_, fun j ↦ le_ciInf fun k ↦ ?_⟩,
      fun i ↦ le_min (add_nonneg hs (hx₁ i)) (add_nonneg ht (hx₂ i)),
      fun j ↦ le_min (add_nonneg hs (hy₁ j)) (add_nonneg ht (hy₂ j))⟩,
    by ext q; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) q <;>
      simp [prodJoinHomeo_apply_local]⟩
  · obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ a k + ((A k).1 i : WithTop ℝ))
    obtain ⟨k₂, hk₂⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ b k + ((A k).1 i : WithTop ℝ))
    have hstep : ∀ {c : Fin l → WithTop ℝ} {x r : ℝ} {k' : Fin l}
        (hx : c k' + ((A k').1 i : WithTop ℝ) ≤ (x : WithTop ℝ))
        (hc : min ((s : WithTop ℝ) + a k') ((t : WithTop ℝ) + b k') ≤ (r : WithTop ℝ) + c k'),
        (⨅ k, min ((s : WithTop ℝ) + a k) ((t : WithTop ℝ) + b k) +
          ((A k).1 i : WithTop ℝ)) ≤ ((r + x : ℝ) : WithTop ℝ) := by
      intro c x r k' hx hc
      have hik := add_le_add_right hx (r : WithTop ℝ)
      rw [WithTop.coe_add]; rw [← add_assoc] at hik
      exact (ciInf_le (Set.finite_range fun k ↦ min ((s : WithTop ℝ) + a k)
        ((t : WithTop ℝ) + b k) + ((A k).1 i : WithTop ℝ)).bddBelow k').trans
        ((add_le_add_left hc _).trans hik)
    dsimp only; rcases le_total (s + x₁ i) (t + x₂ i) with h | h
    · rw [min_eq_left h]; exact hstep (hk₁.trans_le (hlea i)) (min_le_left _ _)
    · rw [min_eq_right h]; exact hstep (hk₂.trans_le (hleb i)) (min_le_right _ _)
  · have hstep : ∀ {c : Fin l → WithTop ℝ} {u r : ℝ},
        (u : WithTop ℝ) ≤ ⨅ k', c k' + ((A k').2 j : WithTop ℝ) →
        ((r + u : ℝ) : WithTop ℝ) ≤ (r : WithTop ℝ) + c k + ((A k).2 j : WithTop ℝ) := by
      intro c u r hge; have hjk := add_le_add_right (hge.trans (ciInf_le (Set.finite_range
        fun k' ↦ c k' + ((A k').2 j : WithTop ℝ)).bddBelow k)) (r : WithTop ℝ)
      rw [WithTop.coe_add, add_assoc]; exact hjk
    dsimp only; rcases le_total ((s : WithTop ℝ) + a k) ((t : WithTop ℝ) + b k) with h | h
    · rw [min_eq_left h]; exact (WithTop.coe_le_coe.mpr (min_le_left _ _)).trans (hstep (hgea j))
    · rw [min_eq_right h]; exact (WithTop.coe_le_coe.mpr (min_le_right _ _)).trans (hstep (hgeb j))

/-- $T_{\mathbb{Q}_\infty, V}(A)$ is Max-Plus convex. -/
theorem isMaxPlusConvex_tropVRSTechMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsMaxPlusConvex ((prodJoinHomeo m n) '' tropVRSTechMax A) :=
  isMaxPlusConvex_tropMax_aux A (by rintro rfl _ h; simp at h) fun s t hs ht hst a b ha hb ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hl; · exact absurd ha (by simp)
    have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
    obtain ⟨ka, hka⟩ := exists_eq_ciSup_of_finite (f := a)
    obtain ⟨kb, hkb⟩ := exists_eq_ciSup_of_finite (f := b)
    refine le_antisymm (ciSup_le fun k ↦ max_le ?_ ?_) ?_
    · exact (add_le_add_right (ha ▸ le_ciSup (Set.finite_range a).bddAbove k) _).trans
        (by simpa using WithBot.coe_le_coe.mpr hs)
    · exact (add_le_add_right (hb ▸ le_ciSup (Set.finite_range b).bddAbove k) _).trans
        (by simpa using WithBot.coe_le_coe.mpr ht)
    · have hm : (0 : WithBot ℝ) = max (s : WithBot ℝ) (t : WithBot ℝ) := by
        simpa [← WithBot.coe_zero] using congrArg ((↑) : ℝ → WithBot ℝ) hst.symm
      rw [hm]; exact max_le
        ((le_max_of_le_left (by simp [hka.trans ha])).trans (le_ciSup (Set.finite_range
          fun k ↦ max ((s : WithBot ℝ) + a k) ((t : WithBot ℝ) + b k)).bddAbove ka))
        ((le_max_of_le_right (by simp [hkb.trans hb])).trans (le_ciSup (Set.finite_range
          fun k ↦ max ((s : WithBot ℝ) + a k) ((t : WithBot ℝ) + b k)).bddAbove kb))

/-- $T_{\mathbb{Q}_\infty, C}(A)$ is Max-Plus convex. -/
theorem isMaxPlusConvex_tropCRSTechMax {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsMaxPlusConvex ((prodJoinHomeo m n) '' tropCRSTechMax A) :=
  isMaxPlusConvex_tropMax_aux A (by rintro rfl _ ⟨k, _⟩; exact Fin.elim0 k)
    fun s t _ _ hst a b ⟨k, hk⟩ _ ↦ ⟨k, fun hmax ↦ by
      have hbot : (s : WithBot ℝ) + a k = ⊥ :=
        le_antisymm (le_trans (le_max_left _ _) hmax.le) bot_le
      cases ha : a k using WithBot.recBotCoe with
      | bot => exact hk ha
      | coe r => rw [ha, ← WithBot.coe_add] at hbot; exact WithBot.coe_ne_bot hbot⟩

/-- $T_{\mathbb{Q}_{-\infty}, V}(A)$ is Min-Plus convex. -/
theorem isMinPlusConvex_tropVRSTechMin {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsMinPlusConvex ((prodJoinHomeo m n) '' tropVRSTechMin A) :=
  isMinPlusConvex_tropMin_aux A (by rintro rfl _ h; simp at h) fun s t hs ht hst a b ha hb ↦ by
    rcases Nat.eq_zero_or_pos l with rfl | hl; · exact absurd ha (by simp)
    have : Nonempty (Fin l) := Fin.pos_iff_nonempty.mp hl
    obtain ⟨ka, hka⟩ := exists_eq_ciInf_of_finite (f := a)
    obtain ⟨kb, hkb⟩ := exists_eq_ciInf_of_finite (f := b)
    refine le_antisymm ?_ (le_ciInf fun k ↦ le_min ?_ ?_)
    · have hm : min (s : WithTop ℝ) (t : WithTop ℝ) = (0 : WithTop ℝ) := by
        simpa [← WithTop.coe_zero] using congrArg ((↑) : ℝ → WithTop ℝ) hst
      rw [← hm]; exact le_min
        ((ciInf_le (Set.finite_range fun k ↦ min ((s : WithTop ℝ) + a k)
          ((t : WithTop ℝ) + b k)).bddBelow ka).trans (min_le_of_left_le (by simp [hka.trans ha])))
        ((ciInf_le (Set.finite_range fun k ↦ min ((s : WithTop ℝ) + a k)
          ((t : WithTop ℝ) + b k)).bddBelow kb).trans (min_le_of_right_le (by simp [hkb.trans hb])))
    · exact (WithTop.coe_le_coe.mpr hs).trans (le_add_of_nonneg_right
        (ha ▸ ciInf_le (Set.finite_range a).bddBelow k))
    · exact (WithTop.coe_le_coe.mpr ht).trans (le_add_of_nonneg_right
        (hb ▸ ciInf_le (Set.finite_range b).bddBelow k))

/-- $T_{\mathbb{Q}_{-\infty}, C}(A)$ is Min-Plus convex. -/
theorem isMinPlusConvex_tropCRSTechMin {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsMinPlusConvex ((prodJoinHomeo m n) '' tropCRSTechMin A) :=
  isMinPlusConvex_tropMin_aux A (by rintro rfl _ ⟨k, _⟩; exact Fin.elim0 k)
    fun s t _ _ hst a b ⟨k, hk⟩ _ ↦ ⟨k, fun hmin ↦ by
      have htop : (s : WithTop ℝ) + a k = ⊤ :=
        le_antisymm le_top (hmin.ge.trans (min_le_left _ _))
      cases ha : a k using WithTop.recTopCoe with
      | top => exact hk ha
      | coe r => rw [ha, ← WithTop.coe_add] at htop; exact WithTop.coe_ne_top htop⟩

end TropicalModelsAndAxioms
end Papers.arxiv_2408_08130
