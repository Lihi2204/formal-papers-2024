module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. V. Tikhonov, "On mixing actions of locally compact groups", arXiv:2412.12352,
https://arxiv.org/abs/2412.12352. Original paper copyright (c) 2024 S. V. Tikhonov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Pseudometrics, Uniform Limits, Separability, and Weak Rokhlin Property

General pseudometric, uniform-limit, separability, and Baire-category foundations corresponding
to Section 1 (Claim 1 and the covering criterion used in Theorem 2 / Lemma 1), Section 2
(double-indexed limits and equivalent pseudometric families), and Section 3 (Claim 6 on the weak
Rokhlin property) of S. V. Tikhonov, *On mixing actions of locally compact groups*
(`main.tex`, `arXiv:2412.12352v1`).

## Main declarations

- `Papers.«arxiv-2412.12352».IsPseudometricFun`, `Papers.«arxiv-2412.12352».pball`:
  unbundled pseudometric functions and open pseudometric balls $(h, x, \varepsilon)$, together
  with canonical `PseudoMetricSpace` and `MetricSpace` constructors.
- `Papers.«arxiv-2412.12352».IsIncreasingSeq`, `Papers.«arxiv-2412.12352».TendstoUniformlyTo`,
  `Papers.«arxiv-2412.12352».le_of_isIncreasingSeq_tendstoUniformlyTo`,
  `Papers.«arxiv-2412.12352».tendstoUniformlyTo_of_bound`:
  monotone sequences of binary real functions and uniform limits of pseudometric sequences.
- `Papers.«arxiv-2412.12352».isOpen_pball_of_le_dist`,
  `Papers.«arxiv-2412.12352».hasBasis_nhds_pball_of_tendstoUniformlyTo`,
  `Papers.«arxiv-2412.12352».isTopologicalBasis_pball_of_tendstoUniformlyTo`:
  balls of an increasing sequence of pseudometrics converging uniformly to `dist` form a
  neighborhood basis and topological basis.
- `Papers.«arxiv-2412.12352».hasBasis_nhds_of_double_tendstoUniformlyTo`,
  `Papers.«arxiv-2412.12352».isTopologicalBasis_of_double_tendstoUniformlyTo`,
  `Papers.«arxiv-2412.12352».hasBasis_nhds_pball_of_equiv`,
  `Papers.«arxiv-2412.12352».isTopologicalBasis_pball_of_equiv`,
  `Papers.«arxiv-2412.12352».topologicalSpace_eq_of_pball_subset`:
  double-indexed uniform limits, bi-Lipschitz equivalent pseudometric families, and equality of
  topologies induced by two `PseudoMetricSpace` structures.
- `Papers.«arxiv-2412.12352».separableSpace_of_forall_pos_exists_countable_cover`,
  `Papers.«arxiv-2412.12352».separableSpace_of_tendstoUniformlyTo_cover`:
  separability via countable small-diameter covers and via approximating pseudometrics.
- `Papers.«arxiv-2412.12352».HasWeakRokhlinProperty`,
  `Papers.«arxiv-2412.12352».mem_residual_of_hasWeakRokhlinProperty`,
  `Papers.«arxiv-2412.12352».isGδ_setOf_dense_orbit`,
  `Papers.«arxiv-2412.12352».hasWeakRokhlinProperty_of_exists_dense_orbit`,
  `Papers.«arxiv-2412.12352».hasWeakRokhlinProperty_of_mulAction_exists_dense_orbit`:
  the weak Rokhlin property (comeagerness of dense orbits) and its Baire-category criterion on
  second-countable spaces with a transitive/acting family and a dense orbit.

## Source correspondence

- `main.tex` (`arXiv:2412.12352v1`):
  - Section 1 (`lines 239, 285–327`), Claim 1: `IsPseudometricFun`, `pball`, `IsIncreasingSeq`,
    `TendstoUniformlyTo`, `le_of_isIncreasingSeq_tendstoUniformlyTo`,
    `hasBasis_nhds_pball_of_tendstoUniformlyTo`, `isTopologicalBasis_pball_of_tendstoUniformlyTo`.
  - Section 2 (`lines 764–802`): `hasBasis_nhds_of_double_tendstoUniformlyTo`,
    `isTopologicalBasis_of_double_tendstoUniformlyTo`, `hasBasis_nhds_pball_of_equiv`,
    `isTopologicalBasis_pball_of_equiv`, `topologicalSpace_eq_of_pball_subset`.
  - Section 1 (`lines 505–543, 554–614`): `separableSpace_of_forall_pos_exists_countable_cover`,
    `separableSpace_of_tendstoUniformlyTo_cover`.
  - Section 3 (`lines 804–813, 943–962`), Claim 6: `HasWeakRokhlinProperty`,
    `isGδ_setOf_dense_orbit`, `hasWeakRokhlinProperty_of_exists_dense_orbit`,
    `hasWeakRokhlinProperty_of_mulAction_exists_dense_orbit`.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2412_12352

section Pseudometrics

variable {X : Type*}

/-- A binary real-valued function $\rho : X \to X \to \mathbb{R}$ is a *pseudometric function*
if it vanishes on the diagonal, is symmetric, and satisfies the triangle inequality. -/
def IsPseudometricFun (ρ : X → X → ℝ) : Prop :=
  (∀ x, ρ x x = 0) ∧ (∀ x y, ρ x y = ρ y x) ∧ (∀ x y z, ρ x z ≤ ρ x y + ρ y z)

lemma isPseudometricFun_def (ρ : X → X → ℝ) :
    IsPseudometricFun ρ =
      ((∀ x, ρ x x = 0) ∧ (∀ x y, ρ x y = ρ y x) ∧ (∀ x y z, ρ x z ≤ ρ x y + ρ y z)) := rfl

@[simp, grind =]
lemma isPseudometricFun_iff {ρ : X → X → ℝ} :
    IsPseudometricFun ρ ↔
      (∀ x, ρ x x = 0) ∧ (∀ x y, ρ x y = ρ y x) ∧ (∀ x y z, ρ x z ≤ ρ x y + ρ y z) :=
  Iff.rfl

lemma IsPseudometricFun.self {ρ : X → X → ℝ} (hρ : IsPseudometricFun ρ) (x : X) : ρ x x = 0 :=
  hρ.1 x

lemma IsPseudometricFun.symm {ρ : X → X → ℝ} (hρ : IsPseudometricFun ρ) (x y : X) :
    ρ x y = ρ y x :=
  hρ.2.1 x y

lemma IsPseudometricFun.triangle {ρ : X → X → ℝ} (hρ : IsPseudometricFun ρ) (x y z : X) :
    ρ x z ≤ ρ x y + ρ y z :=
  hρ.2.2 x y z

/-- Every pseudometric function is everywhere nonnegative. -/
lemma IsPseudometricFun.nonneg {ρ : X → X → ℝ} (hρ : IsPseudometricFun ρ) (x y : X) :
    0 ≤ ρ x y := by
  have h : 0 ≤ 2 * ρ x y := by
    calc
      0 = ρ x x := (hρ.self x).symm
      _ ≤ ρ x y + ρ y x := hρ.triangle x y x
      _ = 2 * ρ x y := by rw [hρ.symm y x, two_mul]
  linarith

/-- On any `PseudoMetricSpace X`, `dist` satisfies `IsPseudometricFun`. -/
lemma isPseudometricFun_dist [PseudoMetricSpace X] : IsPseudometricFun (dist : X → X → ℝ) :=
  ⟨dist_self, dist_comm, dist_triangle⟩

/-- Construct a `PseudoMetricSpace` structure from a pseudometric function `ρ`. -/
@[instance_reducible]
def IsPseudometricFun.toPseudoMetricSpace {ρ : X → X → ℝ} (hρ : IsPseudometricFun ρ) :
    PseudoMetricSpace X where
  dist := ρ
  dist_self := hρ.1
  dist_comm := hρ.2.1
  dist_triangle := hρ.2.2

/-- Construct a `MetricSpace` structure from a point-separating pseudometric function `ρ`. -/
@[instance_reducible]
def IsPseudometricFun.toMetricSpace {ρ : X → X → ℝ} (hρ : IsPseudometricFun ρ)
    (hsep : ∀ x y, ρ x y = 0 → x = y) : MetricSpace X :=
  { hρ.toPseudoMetricSpace with eq_of_dist_eq_zero := hsep _ _ }

/-- The open `ρ`-ball of radius `ε` centered at `x`, corresponding to `(ρ, x, ε)` in the
source paper. -/
def pball (ρ : X → X → ℝ) (x : X) (ε : ℝ) : Set X := {y | ρ x y < ε}

lemma pball_def (ρ : X → X → ℝ) (x : X) (ε : ℝ) :
    pball ρ x ε = {y | ρ x y < ε} := rfl

@[simp, grind =]
lemma mem_pball {ρ : X → X → ℝ} {x y : X} {ε : ℝ} :
    y ∈ pball ρ x ε ↔ ρ x y < ε :=
  Iff.rfl

lemma mem_pball_self {ρ : X → X → ℝ} (hρ : IsPseudometricFun ρ) (x : X) {ε : ℝ} (hε : 0 < ε) :
    x ∈ pball ρ x ε := by
  simp [hρ.self x, hε]

lemma pball_mono {ρ : X → X → ℝ} {x : X} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    pball ρ x ε₁ ⊆ pball ρ x ε₂ :=
  fun _ hy ↦ lt_of_lt_of_le hy hε

lemma pball_antitone_fun {ρ₁ ρ₂ : X → X → ℝ} (h : ∀ x y, ρ₂ x y ≤ ρ₁ x y) (x : X) (ε : ℝ) :
    pball ρ₁ x ε ⊆ pball ρ₂ x ε :=
  fun y hy ↦ lt_of_le_of_lt (h x y) hy

lemma pball_dist_eq_ball [PseudoMetricSpace X] (x : X) (ε : ℝ) :
    pball (dist : X → X → ℝ) x ε = Metric.ball x ε := by
  ext y
  rw [mem_pball, Metric.mem_ball']

end Pseudometrics

section IncreasingAndUniformLimits

variable {X : Type*}

/-- A sequence of real-valued binary functions `b : ℕ → X → X → ℝ` is *increasing* if
`n ≤ m` implies `b n x y ≤ b m x y` for all `x, y`. -/
def IsIncreasingSeq (b : ℕ → X → X → ℝ) : Prop :=
  ∀ ⦃n m : ℕ⦄, n ≤ m → ∀ x y, b n x y ≤ b m x y

lemma isIncreasingSeq_def (b : ℕ → X → X → ℝ) :
    IsIncreasingSeq b = (∀ ⦃n m : ℕ⦄, n ≤ m → ∀ x y, b n x y ≤ b m x y) := rfl

@[simp, grind =]
lemma isIncreasingSeq_iff {b : ℕ → X → X → ℝ} :
    IsIncreasingSeq b ↔ ∀ ⦃n m : ℕ⦄, n ≤ m → ∀ x y, b n x y ≤ b m x y :=
  Iff.rfl

/-- Equivalence between non-strict (`n ≤ m`) and strict (`n < m`) monotonicity for sequences of
binary functions. -/
theorem isIncreasingSeq_iff_lt {b : ℕ → X → X → ℝ} :
    IsIncreasingSeq b ↔ ∀ ⦃n m : ℕ⦄, n < m → ∀ x y, b n x y ≤ b m x y := by
  refine ⟨fun hb n m hnm x y ↦ hb hnm.le x y, fun hb n m hnm x y ↦ ?_⟩
  rcases hnm.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact hb hlt x y

/-- A sequence `b : ℕ → X → X → ℝ` converges uniformly to `bLim : X → X → ℝ` if for every
`ε > 0`, there exists `n` such that for all `m > n` and all `x, y`, `|b m x y - bLim x y| < ε`. -/
def TendstoUniformlyTo (b : ℕ → X → X → ℝ) (bLim : X → X → ℝ) : Prop :=
  ∀ ε > 0, ∃ n, ∀ m, n < m → ∀ x y, |b m x y - bLim x y| < ε

lemma tendstoUniformlyTo_def (b : ℕ → X → X → ℝ) (bLim : X → X → ℝ) :
    TendstoUniformlyTo b bLim =
      (∀ ε > 0, ∃ n, ∀ m, n < m → ∀ x y, |b m x y - bLim x y| < ε) := rfl

@[simp, grind =]
lemma tendstoUniformlyTo_iff {b : ℕ → X → X → ℝ} {bLim : X → X → ℝ} :
    TendstoUniformlyTo b bLim ↔
      ∀ ε > 0, ∃ n, ∀ m, n < m → ∀ x y, |b m x y - bLim x y| < ε :=
  Iff.rfl

/-- An increasing sequence converging uniformly (or even pointwise) to `bLim` is bounded above
by `bLim` termwise. -/
theorem le_of_isIncreasingSeq_tendstoUniformlyTo {b : ℕ → X → X → ℝ} {bLim : X → X → ℝ}
    (hb : IsIncreasingSeq b) (hlim : TendstoUniformlyTo b bLim) (n : ℕ) (x y : X) :
    b n x y ≤ bLim x y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hlim ε hε
  let m := max n N + 1
  have hnm : n ≤ m := le_trans (le_max_left n N) (Nat.le_succ _)
  have hNm : N < m := Nat.lt_succ_of_le (le_max_right n N)
  have h1 : b n x y ≤ b m x y := hb hnm x y
  have h2 : b m x y - bLim x y < ε := (abs_lt.mp (hN m hNm x y)).2
  linarith

/-- Convenient constructor for `TendstoUniformlyTo` from an upper bound `b n ≤ bLim` and a
uniform modulus `r n → 0`. -/
theorem tendstoUniformlyTo_of_bound {b : ℕ → X → X → ℝ} {bLim : X → X → ℝ}
    (hle : ∀ n x y, b n x y ≤ bLim x y)
    (hbound : ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ ∀ n x y, bLim x y - b n x y ≤ r n) :
    TendstoUniformlyTo b bLim := by
  intro ε hε
  obtain ⟨r, hr0, hr⟩ := hbound
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hr0) ε hε
  refine ⟨N, fun m hm x y ↦ ?_⟩
  have h1 : 0 ≤ bLim x y - b m x y := sub_nonneg.mpr (hle m x y)
  have h2 : bLim x y - b m x y < ε := by
    have hrm : |r m| < ε := by
      simpa [Real.dist_eq] using hN m hm.le
    exact (hr m x y).trans_lt (lt_of_le_of_lt (le_abs_self (r m)) hrm)
  rw [abs_sub_comm, abs_of_nonneg h1]
  exact h2

/-- If `b` satisfies `TendstoUniformlyTo b bLim`, then `bLim` is a pseudometric function
whenever each `b n` is. -/
theorem isPseudometricFun_of_tendstoUniformlyTo {b : ℕ → X → X → ℝ} {bLim : X → X → ℝ}
    (hpm : ∀ n, IsPseudometricFun (b n)) (hlim : TendstoUniformlyTo b bLim) :
    IsPseudometricFun bLim := by
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := hlim ε hε
      have := (abs_lt.mp (hN (N + 1) (Nat.lt_succ_self N) x x)).1
      rw [(hpm (N + 1)).self x] at this
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := hlim ε hε
      have := (abs_lt.mp (hN (N + 1) (Nat.lt_succ_self N) x x)).2
      rw [(hpm (N + 1)).self x] at this
      linarith
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := hlim (ε / 2) (half_pos hε)
      let m := N + 1
      have h1 := (abs_lt.mp (hN m (Nat.lt_succ_self N) x y)).1
      have h2 := (abs_lt.mp (hN m (Nat.lt_succ_self N) y x)).2
      rw [(hpm m).symm x y] at h1
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := hlim (ε / 2) (half_pos hε)
      let m := N + 1
      have h1 := (abs_lt.mp (hN m (Nat.lt_succ_self N) y x)).1
      have h2 := (abs_lt.mp (hN m (Nat.lt_succ_self N) x y)).2
      rw [(hpm m).symm x y] at h2
      linarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hlim (ε / 3) (by positivity)
    let m := N + 1
    have h1 := (abs_lt.mp (hN m (Nat.lt_succ_self N) x z)).1
    have h2 := (abs_lt.mp (hN m (Nat.lt_succ_self N) x y)).2
    have h3 := (abs_lt.mp (hN m (Nat.lt_succ_self N) y z)).2
    have htri := (hpm m).triangle x y z
    linarith

/-- In a `PseudoMetricSpace X`, any open ball of a pseudometric function `ρ ≤ dist` is open. -/
theorem isOpen_pball_of_le_dist [PseudoMetricSpace X] {ρ : X → X → ℝ} (hρ : IsPseudometricFun ρ)
    (hle : ∀ x y, ρ x y ≤ dist x y) (x : X) (ε : ℝ) : IsOpen (pball ρ x ε) := by
  rw [Metric.isOpen_iff]
  intro y hy
  refine ⟨ε - ρ x y, sub_pos.mpr hy, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball] at hz
  rw [mem_pball]
  calc
    ρ x z ≤ ρ x y + ρ y z := hρ.triangle x y z
    _ ≤ ρ x y + dist y z := add_le_add le_rfl (hle y z)
    _ < ρ x y + (ε - ρ x y) := by rw [dist_comm] at hz; linarith
    _ = ε := by ring

/-- If an increasing sequence of pseudometric functions `b n` converges uniformly to `dist`, then
the pseudometric balls `pball (b n) x ε` (`ε > 0`) form a neighborhood basis at every `x : X`. -/
theorem hasBasis_nhds_pball_of_tendstoUniformlyTo [PseudoMetricSpace X]
    {b : ℕ → X → X → ℝ} (hpm : ∀ n, IsPseudometricFun (b n)) (hinc : IsIncreasingSeq b)
    (hlim : TendstoUniformlyTo b dist) (x : X) :
    (𝓝 x).HasBasis (fun p : ℕ × ℝ ↦ 0 < p.2) (fun p ↦ pball (b p.1) x p.2) := by
  have hle : ∀ n a c, b n a c ≤ dist a c :=
    fun n a c ↦ le_of_isIncreasingSeq_tendstoUniformlyTo hinc hlim n a c
  refine Metric.nhds_basis_ball.to_hasBasis' ?_ ?_
  · intro ε hε
    obtain ⟨N, hN⟩ := hlim (ε / 2) (half_pos hε)
    let n := N + 1
    refine ⟨(n, ε / 2), half_pos hε, fun y hy ↦ ?_⟩
    rw [mem_pball] at hy
    rw [Metric.mem_ball, dist_comm]
    have hdiff := (abs_lt.mp (hN n (Nat.lt_succ_self N) x y)).1
    linarith
  · rintro ⟨n, ε⟩ hε
    refine (isOpen_pball_of_le_dist (hpm n) (hle n) x ε).mem_nhds ?_
    exact mem_pball_self (hpm n) x hε

/-- If an increasing sequence of pseudometric functions `b n` converges uniformly to `dist`, then
the collection `{pball (b n) x ε | n : ℕ, x : X, ε > 0}` forms a topological basis for the metric
topology on `X`. -/
theorem isTopologicalBasis_pball_of_tendstoUniformlyTo [PseudoMetricSpace X]
    {b : ℕ → X → X → ℝ} (hpm : ∀ n, IsPseudometricFun (b n)) (hinc : IsIncreasingSeq b)
    (hlim : TendstoUniformlyTo b dist) :
    TopologicalSpace.IsTopologicalBasis
      {U : Set X | ∃ (n : ℕ) (x : X) (ε : ℝ), 0 < ε ∧ U = pball (b n) x ε} := by
  have hle : ∀ n a c, b n a c ≤ dist a c :=
    fun n a c ↦ le_of_isIncreasingSeq_tendstoUniformlyTo hinc hlim n a c
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro U ⟨n, x, ε, _, rfl⟩
    exact isOpen_pball_of_le_dist (hpm n) (hle n) x ε
  · intro a U ha hU
    obtain ⟨⟨n, ε⟩, hε, hsub⟩ :=
      (hasBasis_nhds_pball_of_tendstoUniformlyTo hpm hinc hlim a).mem_iff.mp (hU.mem_nhds ha)
    exact ⟨pball (b n) a ε, ⟨n, a, ε, hε, rfl⟩, mem_pball_self (hpm n) a hε, hsub⟩

end IncreasingAndUniformLimits

section DoubleLimitsAndEquivalentFamilies

variable {X : Type*}

/-- Double-indexed uniform limit neighborhood basis: if `b n` is an increasing sequence of
pseudometrics converging uniformly to `dist`, and for each `n`, `c n k` is an increasing sequence
of pseudometrics converging uniformly to `b n`, then `{pball (c n k) x ε}` is a neighborhood basis
at every `x : X`. -/
theorem hasBasis_nhds_of_double_tendstoUniformlyTo [PseudoMetricSpace X]
    {b : ℕ → X → X → ℝ} {c : ℕ → ℕ → X → X → ℝ}
    (hb_pm : ∀ n, IsPseudometricFun (b n)) (hb_inc : IsIncreasingSeq b)
    (hb_lim : TendstoUniformlyTo b dist)
    (hc_pm : ∀ n k, IsPseudometricFun (c n k)) (hc_inc : ∀ n, IsIncreasingSeq (c n))
    (hc_lim : ∀ n, TendstoUniformlyTo (c n) (b n)) (x : X) :
    (𝓝 x).HasBasis (fun p : (ℕ × ℕ) × ℝ ↦ 0 < p.2)
      (fun p ↦ pball (c p.1.1 p.1.2) x p.2) := by
  have hle_b : ∀ n a d, b n a d ≤ dist a d :=
    fun n a d ↦ le_of_isIncreasingSeq_tendstoUniformlyTo hb_inc hb_lim n a d
  have hle_c : ∀ n k a d, c n k a d ≤ dist a d := fun n k a d ↦
    (le_of_isIncreasingSeq_tendstoUniformlyTo (hc_inc n) (hc_lim n) k a d).trans (hle_b n a d)
  refine (hasBasis_nhds_pball_of_tendstoUniformlyTo hb_pm hb_inc hb_lim x).to_hasBasis' ?_ ?_
  · rintro ⟨n, ε⟩ hε
    obtain ⟨K, hK⟩ := hc_lim n (ε / 2) (half_pos hε)
    let k := K + 1
    refine ⟨((n, k), ε / 2), half_pos hε, fun y hy ↦ ?_⟩
    rw [mem_pball] at hy ⊢
    have hdiff := (abs_lt.mp (hK k (Nat.lt_succ_self K) x y)).1
    linarith
  · rintro ⟨⟨n, k⟩, ε⟩ hε
    exact (isOpen_pball_of_le_dist (hc_pm n k) (hle_c n k) x ε).mem_nhds
      (mem_pball_self (hc_pm n k) x hε)

/-- Double-indexed uniform limit topological basis: if `b n` increases uniformly to `dist` and each
`c n k` increases uniformly to `b n`, then `{pball (c n k) x ε | n k : ℕ, x : X, ε > 0}` is a
topological basis on `X`. -/
theorem isTopologicalBasis_of_double_tendstoUniformlyTo [PseudoMetricSpace X]
    {b : ℕ → X → X → ℝ} {c : ℕ → ℕ → X → X → ℝ}
    (hb_pm : ∀ n, IsPseudometricFun (b n)) (hb_inc : IsIncreasingSeq b)
    (hb_lim : TendstoUniformlyTo b dist)
    (hc_pm : ∀ n k, IsPseudometricFun (c n k)) (hc_inc : ∀ n, IsIncreasingSeq (c n))
    (hc_lim : ∀ n, TendstoUniformlyTo (c n) (b n)) :
    TopologicalSpace.IsTopologicalBasis
      {U : Set X | ∃ (n k : ℕ) (x : X) (ε : ℝ), 0 < ε ∧ U = pball (c n k) x ε} := by
  have hle_b : ∀ n a d, b n a d ≤ dist a d :=
    fun n a d ↦ le_of_isIncreasingSeq_tendstoUniformlyTo hb_inc hb_lim n a d
  have hle_c : ∀ n k a d, c n k a d ≤ dist a d := fun n k a d ↦
    (le_of_isIncreasingSeq_tendstoUniformlyTo (hc_inc n) (hc_lim n) k a d).trans (hle_b n a d)
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro U ⟨n, k, x, ε, _, rfl⟩
    exact isOpen_pball_of_le_dist (hc_pm n k) (hle_c n k) x ε
  · intro a U ha hU
    have hbas :=
      hasBasis_nhds_of_double_tendstoUniformlyTo hb_pm hb_inc hb_lim hc_pm hc_inc hc_lim a
    obtain ⟨⟨⟨n, k⟩, ε⟩, hε, hsub⟩ := hbas.mem_iff.mp (hU.mem_nhds ha)
    exact ⟨pball (c n k) a ε, ⟨n, k, a, ε, hε, rfl⟩, mem_pball_self (hc_pm n k) a hε, hsub⟩

/-- Openness of `pball b₂ y ε` transferred from `b₁` under `b₂ ≤ c₂ * b₁` (`0 < c₂`). -/
private lemma isOpen_pball_of_upper_mul_bound [TopologicalSpace X] {b₁ b₂ : X → X → ℝ}
    (hpm₁ : IsPseudometricFun b₁) (hpm₂ : IsPseudometricFun b₂)
    {c₂ : ℝ} (hc₂ : 0 < c₂) (hbound : ∀ x y, b₂ x y ≤ c₂ * b₁ x y)
    (hopen₁ : ∀ x ε, 0 < ε → IsOpen (pball b₁ x ε)) (y : X) (ε : ℝ) :
    IsOpen (pball b₂ y ε) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have hpos : 0 < (ε - b₂ y z) / c₂ := div_pos (sub_pos.mpr hz) hc₂
  refine Filter.mem_of_superset
    ((hopen₁ z ((ε - b₂ y z) / c₂) hpos).mem_nhds (mem_pball_self hpm₁ z hpos)) ?_
  intro w hw
  rw [mem_pball] at hw ⊢
  have hmul : c₂ * b₁ z w < ε - b₂ y z := by
    rw [mul_comm]
    exact (lt_div_iff₀ hc₂).mp hw
  have hzw : b₂ z w < ε - b₂ y z := (hbound z w).trans_lt hmul
  linarith [hpm₂.triangle y z w]

/-- Neighborhood-basis transfer between two bi-Lipschitz equivalent families of pseudometric
functions on a topological space `X`. -/
theorem hasBasis_nhds_pball_of_equiv {ι : Type*} [TopologicalSpace X]
    {b₁ b₂ : ι → X → X → ℝ}
    (hpm₁ : ∀ i, IsPseudometricFun (b₁ i)) (hpm₂ : ∀ i, IsPseudometricFun (b₂ i))
    (heq : ∀ i, ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ x y, c₁ * b₁ i x y ≤ b₂ i x y ∧ b₂ i x y ≤ c₂ * b₁ i x y)
    (hopen₁ : ∀ i x ε, 0 < ε → IsOpen (pball (b₁ i) x ε))
    (hbasis₁ : TopologicalSpace.IsTopologicalBasis
      {U : Set X | ∃ (i : ι) (x : X) (ε : ℝ), 0 < ε ∧ U = pball (b₁ i) x ε})
    (x : X) :
    (𝓝 x).HasBasis (fun p : ι × ℝ ↦ 0 < p.2) (fun p ↦ pball (b₂ p.1) x p.2) := by
  have hopen₂ : ∀ i y ε, 0 < ε → IsOpen (pball (b₂ i) y ε) := by
    intro i y ε _
    obtain ⟨_, _, c₂, hc₂, hbound⟩ := heq i
    exact isOpen_pball_of_upper_mul_bound (hpm₁ i) (hpm₂ i) hc₂ (fun a b ↦ (hbound a b).2)
      (hopen₁ i) y ε
  refine (hbasis₁.nhds_hasBasis).to_hasBasis' ?_ ?_
  · rintro U ⟨⟨i, y, ε, hε, rfl⟩, hxU⟩
    rw [mem_pball] at hxU
    obtain ⟨c₁, hc₁, _, _, hbound⟩ := heq i
    have hpos : 0 < c₁ * (ε - b₁ i y x) := mul_pos hc₁ (sub_pos.mpr hxU)
    refine ⟨(i, c₁ * (ε - b₁ i y x)), hpos, fun w hw ↦ ?_⟩
    rw [mem_pball] at hw ⊢
    have h1 : c₁ * b₁ i x w < c₁ * (ε - b₁ i y x) := (hbound x w).1.trans_lt hw
    have h2 : b₁ i x w < ε - b₁ i y x := lt_of_mul_lt_mul_left h1 hc₁.le
    linarith [(hpm₁ i).triangle y x w]
  · rintro ⟨i, ε⟩ hε
    exact (hopen₂ i x ε hε).mem_nhds (mem_pball_self (hpm₂ i) x hε)

/-- Topological-basis transfer between two bi-Lipschitz equivalent families of pseudometric
functions on a topological space `X`. -/
theorem isTopologicalBasis_pball_of_equiv {ι : Type*} [TopologicalSpace X]
    {b₁ b₂ : ι → X → X → ℝ}
    (hpm₁ : ∀ i, IsPseudometricFun (b₁ i)) (hpm₂ : ∀ i, IsPseudometricFun (b₂ i))
    (heq : ∀ i, ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ x y, c₁ * b₁ i x y ≤ b₂ i x y ∧ b₂ i x y ≤ c₂ * b₁ i x y)
    (hopen₁ : ∀ i x ε, 0 < ε → IsOpen (pball (b₁ i) x ε))
    (hbasis₁ : TopologicalSpace.IsTopologicalBasis
      {U : Set X | ∃ (i : ι) (x : X) (ε : ℝ), 0 < ε ∧ U = pball (b₁ i) x ε}) :
    TopologicalSpace.IsTopologicalBasis
      {U : Set X | ∃ (i : ι) (x : X) (ε : ℝ), 0 < ε ∧ U = pball (b₂ i) x ε} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro U ⟨i, y, ε, _, rfl⟩
    obtain ⟨_, _, c₂, hc₂, hbound⟩ := heq i
    exact isOpen_pball_of_upper_mul_bound (hpm₁ i) (hpm₂ i) hc₂ (fun a b ↦ (hbound a b).2)
      (hopen₁ i) y ε
  · intro x U hx hU
    obtain ⟨⟨i, ε⟩, hε, hsub⟩ :=
      (hasBasis_nhds_pball_of_equiv hpm₁ hpm₂ heq hopen₁ hbasis₁ x).mem_iff.mp (hU.mem_nhds hx)
    exact ⟨pball (b₂ i) x ε, ⟨i, x, ε, hε, rfl⟩, mem_pball_self (hpm₂ i) x hε, hsub⟩

/-- Two `PseudoMetricSpace` structures on `X` induce the same topology iff around every point
every open ball of one contains an open ball of the other. -/
theorem topologicalSpace_eq_of_pball_subset (m₁ m₂ : PseudoMetricSpace X) :
    m₁.toUniformSpace.toTopologicalSpace = m₂.toUniformSpace.toTopologicalSpace ↔
      ∀ x : X, ∀ ε > 0,
        (∃ δ₁ > 0, pball m₁.dist x δ₁ ⊆ pball m₂.dist x ε) ∧
        (∃ δ₂ > 0, pball m₂.dist x δ₂ ⊆ pball m₁.dist x ε) := by
  have hbasis₁ : ∀ x : X, (@nhds X m₁.toUniformSpace.toTopologicalSpace x).HasBasis
      (0 < ·) (fun r ↦ pball m₁.dist x r) := fun x ↦ by
    convert @Metric.nhds_basis_ball X m₁ x using 1
    funext r
    exact (@pball_dist_eq_ball X m₁ x r)
  have hbasis₂ : ∀ x : X, (@nhds X m₂.toUniformSpace.toTopologicalSpace x).HasBasis
      (0 < ·) (fun r ↦ pball m₂.dist x r) := fun x ↦ by
    convert @Metric.nhds_basis_ball X m₂ x using 1
    funext r
    exact (@pball_dist_eq_ball X m₂ x r)
  constructor
  · intro h x ε hε
    have hnhds : @nhds X m₁.toUniformSpace.toTopologicalSpace x =
        @nhds X m₂.toUniformSpace.toTopologicalSpace x := by rw [h]
    constructor
    · exact (hbasis₁ x).mem_iff.mp (hnhds ▸ (hbasis₂ x).mem_of_mem hε)
    · exact (hbasis₂ x).mem_iff.mp (hnhds.symm ▸ (hbasis₁ x).mem_of_mem hε)
  · intro h
    refine TopologicalSpace.ext_nhds fun x ↦ ?_
    exact (hbasis₁ x).eq_of_same_basis
      ((hbasis₂ x).to_hasBasis (fun ε hε ↦ (h x ε hε).1) (fun ε hε ↦ (h x ε hε).2))

end DoubleLimitsAndEquivalentFamilies

section Separability

variable {X : Type*}

/-- If a `PseudoMetricSpace X` admits for every `ε > 0` a countable cover by sets of diameter
strictly less than `ε`, then `X` is separable (in fact second-countable). -/
theorem separableSpace_of_forall_pos_exists_countable_cover [PseudoMetricSpace X]
    (hcov : ∀ ε > 0, ∃ (ι : Type*) (_ : Countable ι) (U : ι → Set X),
      (⋃ i, U i = Set.univ) ∧ ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε) :
    SeparableSpace X := by
  have hsc : SecondCountableTopology X := by
    refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
    obtain ⟨ι, hι, U, hU_univ, hU_diam⟩ := hcov ε hε
    classical
    let J := {i : ι // (U i).Nonempty}
    have hJ : Countable J := Subtype.countable
    choose rep hrep using fun i : J ↦ i.2
    refine ⟨Set.range rep, Set.countable_range rep, fun x ↦ ?_⟩
    have hx : x ∈ ⋃ i, U i := hU_univ ▸ Set.mem_univ x
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    let j : J := ⟨i, x, hxi⟩
    refine ⟨rep j, Set.mem_range_self j, ?_⟩
    exact (hU_diam i x hxi (rep j) (hrep j)).le
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- If a `PseudoMetricSpace X` admits for every `ε > 0` a countable cover by sets of diameter
at most `ε`, then `X` is separable. -/
theorem separableSpace_of_forall_pos_exists_countable_cover_le [PseudoMetricSpace X]
    (hcov : ∀ ε > 0, ∃ (ι : Type*) (_ : Countable ι) (U : ι → Set X),
      (⋃ i, U i = Set.univ) ∧ ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ ε) :
    SeparableSpace X := by
  have hsc : SecondCountableTopology X := by
    refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
    obtain ⟨ι, hι, U, hU_univ, hU_diam⟩ := hcov ε hε
    classical
    let J := {i : ι // (U i).Nonempty}
    have hJ : Countable J := Subtype.countable
    choose rep hrep using fun i : J ↦ i.2
    refine ⟨Set.range rep, Set.countable_range rep, fun x ↦ ?_⟩
    have hx : x ∈ ⋃ i, U i := hU_univ ▸ Set.mem_univ x
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
    let j : J := ⟨i, x, hxi⟩
    refine ⟨rep j, Set.mem_range_self j, ?_⟩
    exact hU_diam i x hxi (rep j) (hrep j)
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- Separability criterion via an approximating sequence of functions `b n` converging uniformly
to `dist`: if every `(n, ε > 0)` admits a countable cover of `b n`-diameter `< ε`, then `X` is
separable. -/
theorem separableSpace_of_tendstoUniformlyTo_cover [PseudoMetricSpace X]
    {b : ℕ → X → X → ℝ} (hlim : TendstoUniformlyTo b dist)
    (hcov : ∀ n : ℕ, ∀ ε > 0, ∃ (ι : Type*) (_ : Countable ι) (U : ι → Set X),
      (⋃ i, U i = Set.univ) ∧ ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, b n x y < ε) :
    SeparableSpace X := by
  refine separableSpace_of_forall_pos_exists_countable_cover fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hlim (ε / 2) (half_pos hε)
  let n := N + 1
  obtain ⟨ι, hι, U, hU_univ, hU_diam⟩ := hcov n (ε / 2) (half_pos hε)
  refine ⟨ι, hι, U, hU_univ, fun i x hx y hy ↦ ?_⟩
  have h1 : |b n x y - dist x y| < ε / 2 := hN n (Nat.lt_succ_self N) x y
  have h2 : dist x y - b n x y < ε / 2 := by linarith [(abs_lt.mp h1).1]
  have h3 : b n x y < ε / 2 := hU_diam i x hx y hy
  linarith

end Separability

section WeakRokhlinProperty

variable {X G : Type*}

/-- A continuous action (or indexed family of maps) `act : G → X → X` on a topological space `X`
has the *weak Rokhlin property* if the set of points with a dense orbit is a dense `Gδ` set. -/
def HasWeakRokhlinProperty [TopologicalSpace X] (act : G → X → X) : Prop :=
  IsGδ {x : X | Dense (Set.range (fun g ↦ act g x))} ∧
    Dense {x : X | Dense (Set.range (fun g ↦ act g x))}

lemma hasWeakRokhlinProperty_def [TopologicalSpace X] (act : G → X → X) :
    HasWeakRokhlinProperty act =
      (IsGδ {x : X | Dense (Set.range (fun g ↦ act g x))} ∧
        Dense {x : X | Dense (Set.range (fun g ↦ act g x))}) := rfl

@[simp, grind =]
lemma hasWeakRokhlinProperty_iff [TopologicalSpace X] (act : G → X → X) :
    HasWeakRokhlinProperty act ↔
      IsGδ {x : X | Dense (Set.range (fun g ↦ act g x))} ∧
        Dense {x : X | Dense (Set.range (fun g ↦ act g x))} :=
  Iff.rfl

/-- Points with a dense orbit form a residual (comeager) set whenever `act` satisfies the weak
Rokhlin property. -/
theorem mem_residual_of_hasWeakRokhlinProperty [TopologicalSpace X] {act : G → X → X}
    (h : HasWeakRokhlinProperty act) :
    {x : X | Dense (Set.range (fun g ↦ act g x))} ∈ residual X :=
  residual_of_dense_Gδ h.1 h.2

/-- In any second-countable topological space, if every map `act g` is continuous, then the set
of points with a dense `act`-orbit is a `Gδ` set. -/
theorem isGδ_setOf_dense_orbit [TopologicalSpace X] [SecondCountableTopology X]
    {act : G → X → X} (hcont : ∀ g, Continuous (act g)) :
    IsGδ {x : X | Dense (Set.range (fun g ↦ act g x))} := by
  let B := {U ∈ TopologicalSpace.countableBasis X | U.Nonempty}
  have hB_count : B.Countable := (TopologicalSpace.countable_countableBasis X).mono (sep_subset _ _)
  have hbasis := TopologicalSpace.isBasis_countableBasis X
  have heq : {x : X | Dense (Set.range (fun g ↦ act g x))} =
      ⋂ U ∈ B, ⋃ g : G, (act g) ⁻¹' U := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage]
    rw [hbasis.dense_iff]
    constructor
    · intro h U ⟨hUB, hUne⟩
      obtain ⟨y, hyU, hyR⟩ := h U hUB hUne
      obtain ⟨g, rfl⟩ := hyR
      exact ⟨g, hyU⟩
    · intro h U hUB hUne
      obtain ⟨g, hg⟩ := h U ⟨hUB, hUne⟩
      exact ⟨act g x, hg, Set.mem_range_self g⟩
  rw [heq]
  refine IsGδ.biInter_of_isOpen hB_count fun U hU ↦ ?_
  exact isOpen_iUnion fun g ↦
    (TopologicalSpace.isOpen_of_mem_countableBasis hU.1).preimage (hcont g)

/-- Baire-category criterion for the weak Rokhlin property: on a second-countable space `X`, if
every `act g` is continuous, the family satisfies left-transitivity of orbits
(`∀ g₁ g₂, ∃ g₃, ∀ x, act g₃ (act g₂ x) = act g₁ x`, which holds for any group action via
`g₃ = g₁ * g₂⁻¹`), and there exists a point `x₀ : X` with a dense orbit (or `X` is empty), then
`act` has the weak Rokhlin property. -/
theorem hasWeakRokhlinProperty_of_exists_dense_orbit [TopologicalSpace X]
    [SecondCountableTopology X] {act : G → X → X} (hcont : ∀ g, Continuous (act g))
    (hdiv : ∀ g₁ g₂, ∃ g₃, ∀ x, act g₃ (act g₂ x) = act g₁ x)
    (horbit : IsEmpty X ∨ ∃ x₀ : X, Dense (Set.range (fun g ↦ act g x₀))) :
    HasWeakRokhlinProperty act := by
  refine ⟨isGδ_setOf_dense_orbit hcont, ?_⟩
  rcases horbit with hEmpty | ⟨x₀, hx₀⟩
  · intro x
    exact hEmpty.elim x
  · refine hx₀.mono ?_
    rintro _ ⟨g, rfl⟩
    rw [Set.mem_ofPred_eq]
    intro y
    refine mem_closure_iff.mpr fun U hU hyU ↦ ?_
    obtain ⟨z, hzU, hzR⟩ := mem_closure_iff.mp (hx₀ y) U hU hyU
    obtain ⟨g', rfl⟩ := hzR
    obtain ⟨g'', hg''⟩ := hdiv g' g
    exact ⟨act g' x₀, hzU, ⟨g'', hg'' x₀⟩⟩

/-- Group-action specialization of `hasWeakRokhlinProperty_of_exists_dense_orbit`. -/
theorem hasWeakRokhlinProperty_of_mulAction_exists_dense_orbit
    [TopologicalSpace X] [SecondCountableTopology X] [Group G] [MulAction G X]
    (hcont : ∀ g : G, Continuous (fun x : X ↦ g • x))
    (horbit : IsEmpty X ∨ ∃ x₀ : X, Dense (Set.range (fun g : G ↦ g • x₀))) :
    HasWeakRokhlinProperty (fun (g : G) (x : X) ↦ g • x) :=
  hasWeakRokhlinProperty_of_exists_dense_orbit hcont
    (fun g₁ g₂ ↦ ⟨g₁ * g₂⁻¹, fun x ↦ by simp [mul_smul]⟩) horbit

end WeakRokhlinProperty

end Papers.arxiv_2412_12352
