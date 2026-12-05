module

/- Source paper attribution (adapted work):
   Title: "Arbitrarily Finely Divisible Matrices"
   Authors: Priyanka Joshi, Helena Šmigoc (2024)
   Source: arXiv:2409.11125 (https://arxiv.org/abs/2409.11125)
   Copyright © 2024 Priyanka Joshi, Helena Šmigoc.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (CC BY 4.0, Section 5).
   Adaptation: Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import PaperLib.LinearAlgebra.Matrix.SpectralConvergence
public import PaperLib.LinearAlgebra.Matrix.StochasticBlocks

/-!
# Foundations for Arbitrarily Finely Divisible Matrices (`arXiv:2409.11125`)

Core definitions, notation, structural bridges, compactness results, and spectral invariants for
arbitrarily finely divisible matrices following Priyanka Joshi and Helena Šmigoc,
*Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`), inside
`namespace Papers.arxiv_2409_11125`:

1. **Exponent sets and coprime integers**:
   - `posNat` models the set of positive natural numbers `{1, 2, ...}`.
   - `arithProgPos a b` and `arithProgNat a b` model `{a * k + b | 1 ≤ k}` and
     `{a * k + b | k : ℕ}` respectively.
   - `coprimePosNat n` models `{x : ℕ | 1 ≤ x ∧ Nat.Coprime x n}`, proved infinite for
     `1 ≤ n` and closed under modular multiplicative inversion into `arithProgPos n 1`.
2. **Matrix root exponents, matrix roots, and limits of roots**:
   - `rootExponents S A`, `matrixRoots S A`, and `rootLimits S A` over a
     matrix ring `Matrix ι ι R`, with canonical complex (`complexRootExponents`,
     `complexMatrixRoots`, `complexRootLimits`), real (`realRootExponents`, `realMatrixRoots`,
     `realRootLimits`), and row-stochastic (`stochasticRootExponents`, `stochasticMatrixRoots`,
     `stochasticRootLimits`) specializations.
   - Embedding bridges under `Matrix.map Complex.ofReal`, monotonicity, divisibility closure under
     positive powers (`dvd_mem_rootExponents_of_pow_closed`), permutation-similarity
     invariance, compactness of `rowStochastic ℝ ι` (`isCompact_rowStochastic`), and
     nonemptiness of `stochasticRootLimits A` when `stochasticRootExponents A` is
     infinite (`stochasticRootLimits_nonempty_of_infinite`).
3. **Divisibility classes and stationary distributions**:
   - `IsInfinitelyDivisibleStochastic A` (`stochasticRootExponents A = posNat`),
     `IsArbitrarilyFinelyDivisible A` (`(stochasticRootExponents A).Infinite`), and
     `IsStationaryDist A w` with uniqueness for irreducible row-stochastic matrices.
4. **Spectral invariants and multiplicity rearrangement matrix**:
   - `nonzeroSpectrum A` (distinct nonzero eigenvalues), `algMult lam A`
     (algebraic multiplicity), `rightGenEigenspace lam A` (right generalized eigenspace),
     `leftGenEigenspace lam A` (left generalized eigenspace), `genEigenspaceInterDim`,
     `multRearrangement A L` (`dim (E(λ, A) ∩ E(ν, L))`), and
     `leftMultRearrangement A L`.

## Main declarations

* `posNat`, `arithProgPos`, `arithProgNat`, `coprimePosNat`,
  `infinite_coprimePosNat`, `exists_mul_mem_arithProgPos_one_of_mem_coprimePosNat`
* `rootExponents`, `matrixRoots`, `rootLimits`, `mem_rootLimits_iff`,
  `mem_rootLimits_iff_spec`, `mem_rootLimits_of_tendsto_atTop`
* `complexRootExponents`, `complexMatrixRoots`, `complexRootLimits`
* `realRootExponents`, `realMatrixRoots`, `realRootLimits`
* `stochasticRootExponents`, `stochasticMatrixRoots`, `stochasticRootLimits`
* `isClosed_rowStochastic`, `isCompact_rowStochastic`,
  `stochasticRootLimits_nonempty_of_infinite`, `dvd_mem_stochasticRootExponents`
* `IsInfinitelyDivisibleStochastic`, `IsArbitrarilyFinelyDivisible`,
  `IsStationaryDist`, `existsUnique_isStationaryDist_of_isIrreducible`
* `nonzeroSpectrum`, `algMult`, `rightGenEigenspace`,
  `leftGenEigenspace`, `genEigenspaceInterDim`, `multRearrangement`,
  `leftMultRearrangement`

## Source correspondence

Corresponds to `AFDmatrices.tex` (`arXiv:2409.11125`):
* Section `\label{sec:background}`: `posNat`, `arithProgPos`,
  `arithProgNat`, `coprimePosNat`, `nonzeroSpectrum`, `algMult`,
  `rightGenEigenspace`, `rootExponents`, `matrixRoots`,
  `complexRootExponents`, `realRootExponents`, `stochasticRootExponents`,
  `complexMatrixRoots`, `realMatrixRoots`, `stochasticMatrixRoots`,
  `IsInfinitelyDivisibleStochastic`.
* Definition `\label{def:limitL}`: `rootLimits`, `mem_rootLimits_iff_spec`,
  `complexRootLimits`, `realRootLimits`, `stochasticRootLimits`.
* Definition `\label{def:multiplicity_rearrangement}` and Remark `\label{rem:left eigenspaces}`:
  `leftGenEigenspace`, `genEigenspaceInterDim`, `multRearrangement`,
  `leftMultRearrangement`.
* Section `\label{sec:L_+(A)}` (divisibility closure, compactness of stochastic limits,
  arbitrarily finely divisible predicate, stationary distribution):
  `dvd_mem_stochasticRootExponents`, `isCompact_rowStochastic`,
  `stochasticRootLimits_nonempty_of_infinite`, `IsArbitrarilyFinelyDivisible`,
  `IsStationaryDist`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2409_11125

/-! ### 1. Positive natural numbers, arithmetic progressions, and coprime sets -/

section NatSets

/-- The set of positive natural numbers `{c : ℕ | 1 ≤ c}`. -/
def posNat : Set ℕ := {c : ℕ | 1 ≤ c}

/-- Definitional expansion of `posNat`. -/
theorem posNat_def : posNat = {c : ℕ | 1 ≤ c} := rfl

@[simp, grind =]
theorem mem_posNat {c : ℕ} : c ∈ posNat ↔ 1 ≤ c := Iff.rfl

theorem one_mem_posNat : 1 ∈ posNat := le_rfl (a := 1)

theorem zero_notMem_posNat : 0 ∉ posNat := by simp

theorem posNat_eq_Ici : posNat = Set.Ici 1 := rfl

theorem infinite_posNat : posNat.Infinite :=
  Set.infinite_iff_exists_gt.mpr fun n ↦ ⟨n + 1, by simp, Nat.lt_succ_self n⟩

/-- The positive-indexed arithmetic progression `{a * k + b | 1 ≤ k}`. -/
def arithProgPos (a b : ℕ) : Set ℕ := {m : ℕ | ∃ k : ℕ, 1 ≤ k ∧ m = a * k + b}

/-- Definitional expansion of `arithProgPos`. -/
theorem arithProgPos_def (a b : ℕ) :
    arithProgPos a b = {m : ℕ | ∃ k : ℕ, 1 ≤ k ∧ m = a * k + b} := rfl

@[simp, grind =]
theorem mem_arithProgPos {a b m : ℕ} :
    m ∈ arithProgPos a b ↔ ∃ k : ℕ, 1 ≤ k ∧ m = a * k + b := Iff.rfl

/-- The zero-indexed arithmetic progression `{a * k + b | k : ℕ}`. -/
def arithProgNat (a b : ℕ) : Set ℕ := {m : ℕ | ∃ k : ℕ, m = a * k + b}

/-- Definitional expansion of `arithProgNat`. -/
theorem arithProgNat_def (a b : ℕ) :
    arithProgNat a b = {m : ℕ | ∃ k : ℕ, m = a * k + b} := rfl

@[simp, grind =]
theorem mem_arithProgNat {a b m : ℕ} :
    m ∈ arithProgNat a b ↔ ∃ k : ℕ, m = a * k + b := Iff.rfl

theorem arithProgPos_subset_arithProgNat (a b : ℕ) : arithProgPos a b ⊆ arithProgNat a b :=
  fun _ ⟨k, _, hk⟩ ↦ ⟨k, hk⟩

theorem arithProgNat_two_one_eq_odd : arithProgNat 2 1 = {m : ℕ | Odd m} := by
  ext m
  simp only [mem_arithProgNat, Set.mem_ofPred_eq, Odd]

/-- The set of positive natural numbers coprime to `n`: `{x : ℕ | 1 ≤ x ∧ Nat.Coprime x n}`. -/
def coprimePosNat (n : ℕ) : Set ℕ := {x : ℕ | 1 ≤ x ∧ Nat.Coprime x n}

/-- Definitional expansion of `coprimePosNat`. -/
theorem coprimePosNat_def (n : ℕ) :
    coprimePosNat n = {x : ℕ | 1 ≤ x ∧ Nat.Coprime x n} := rfl

@[simp, grind =]
theorem mem_coprimePosNat {n x : ℕ} :
    x ∈ coprimePosNat n ↔ 1 ≤ x ∧ Nat.Coprime x n := Iff.rfl

theorem one_mem_coprimePosNat (n : ℕ) : 1 ∈ coprimePosNat n :=
  ⟨le_rfl, Nat.coprime_one_left n⟩

theorem coprimePosNat_subset_posNat (n : ℕ) : coprimePosNat n ⊆ posNat :=
  fun _ hx ↦ hx.1

@[simp]
theorem coprimePosNat_one : coprimePosNat 1 = posNat := by
  ext x
  simp

@[simp]
theorem coprimePosNat_zero : coprimePosNat 0 = {1} := by
  ext x
  simp only [mem_coprimePosNat, Nat.coprime_zero_right, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩

theorem mul_add_one_mem_coprimePosNat (n k : ℕ) : k * n + 1 ∈ coprimePosNat n := by
  refine ⟨Nat.le_add_left 1 (k * n), ?_⟩
  rw [Nat.coprime_comm]
  simp

/-- For `1 ≤ n`, `coprimePosNat n` is infinite. -/
theorem infinite_coprimePosNat {n : ℕ} (hn : 1 ≤ n) : (coprimePosNat n).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ k * n + 1) ?_
    (fun k ↦ mul_add_one_mem_coprimePosNat n k)
  intro a b hab
  have hmul : a * n = b * n := Nat.add_right_cancel hab
  exact Nat.eq_of_mul_eq_mul_right hn hmul

/-- Any `x ∈ coprimePosNat n` (`1 ≤ n`) has a positive multiple lying in
`arithProgPos n 1`. -/
theorem exists_mul_mem_arithProgPos_one_of_mem_coprimePosNat {n x : ℕ} (hn : 1 ≤ n)
    (hx : x ∈ coprimePosNat n) : ∃ y ∈ posNat, x * y ∈ arithProgPos n 1 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨2, by simp, ⟨2 * x - 1, ?_, ?_⟩⟩
    · have := hx.1; omega
    · have := hx.1; omega
  · obtain ⟨y₀, _, hy₀⟩ := Nat.exists_mul_mod_eq_one_of_coprime hx.2 hn2
    have hy₀_pos : 0 < y₀ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hy₀
    let y : ℕ := y₀ + n
    have hy1 : 1 ≤ y := le_trans hn (Nat.le_add_left n y₀)
    have hmod : (x * y) % n = 1 := by
      rw [mul_add, Nat.add_mul_mod_self_right, hy₀]
    have hdiv := Nat.div_add_mod (x * y) n
    have hxy_gt : n < x * y := by
      have hy_gt : n < y := by dsimp [y]; omega
      exact lt_of_lt_of_le hy_gt (Nat.le_mul_of_pos_left y hx.1)
    refine ⟨y, hy1, (x * y) / n, Nat.div_pos hxy_gt.le hn, ?_⟩
    rw [← hmod, hdiv]

end NatSets

/-! ### 2. Matrix root exponents, matrix roots, and root limits -/

section RootSets

section Algebraic
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- The set of positive exponents `c ≥ 1` for which `A` admits a `c`-th root inside `S`. -/
def rootExponents (S : Set (Matrix ι ι R)) (A : Matrix ι ι R) : Set ℕ :=
  {c : ℕ | 1 ≤ c ∧ ∃ B ∈ S, B ^ c = A}

/-- Definitional expansion of `rootExponents`. -/
theorem rootExponents_def (S : Set (Matrix ι ι R)) (A : Matrix ι ι R) :
    rootExponents S A = {c : ℕ | 1 ≤ c ∧ ∃ B ∈ S, B ^ c = A} := rfl

@[simp, grind =]
theorem mem_rootExponents {S : Set (Matrix ι ι R)} {A : Matrix ι ι R} {c : ℕ} :
    c ∈ rootExponents S A ↔ 1 ≤ c ∧ ∃ B ∈ S, B ^ c = A := Iff.rfl

/-- The set of all matrices `B ∈ S` such that `B ^ c = A` for some `1 ≤ c`. -/
def matrixRoots (S : Set (Matrix ι ι R)) (A : Matrix ι ι R) : Set (Matrix ι ι R) :=
  {B : Matrix ι ι R | B ∈ S ∧ ∃ c : ℕ, 1 ≤ c ∧ B ^ c = A}

/-- Definitional expansion of `matrixRoots`. -/
theorem matrixRoots_def (S : Set (Matrix ι ι R)) (A : Matrix ι ι R) :
    matrixRoots S A = {B : Matrix ι ι R | B ∈ S ∧ ∃ c : ℕ, 1 ≤ c ∧ B ^ c = A} := rfl

@[simp, grind =]
theorem mem_matrixRoots {S : Set (Matrix ι ι R)} {A B : Matrix ι ι R} :
    B ∈ matrixRoots S A ↔ B ∈ S ∧ ∃ c : ℕ, 1 ≤ c ∧ B ^ c = A := Iff.rfl

theorem rootExponents_subset_posNat (S : Set (Matrix ι ι R)) (A : Matrix ι ι R) :
    rootExponents S A ⊆ posNat := fun _ hc ↦ hc.1

theorem matrixRoots_subset (S : Set (Matrix ι ι R)) (A : Matrix ι ι R) :
    matrixRoots S A ⊆ S := fun _ hB ↦ hB.1

theorem rootExponents_mono {S T : Set (Matrix ι ι R)} (hST : S ⊆ T) (A : Matrix ι ι R) :
    rootExponents S A ⊆ rootExponents T A :=
  fun _ ⟨hc, B, hB, hpow⟩ ↦ ⟨hc, B, hST hB, hpow⟩

theorem matrixRoots_mono {S T : Set (Matrix ι ι R)} (hST : S ⊆ T) (A : Matrix ι ι R) :
    matrixRoots S A ⊆ matrixRoots T A :=
  fun _ ⟨hB, hc⟩ ↦ ⟨hST hB, hc⟩

theorem one_mem_rootExponents_of_mem {S : Set (Matrix ι ι R)} {A : Matrix ι ι R} (hA : A ∈ S) :
    1 ∈ rootExponents S A :=
  ⟨le_rfl, A, hA, pow_one A⟩

theorem self_mem_matrixRoots_of_mem {S : Set (Matrix ι ι R)} {A : Matrix ι ι R} (hA : A ∈ S) :
    A ∈ matrixRoots S A :=
  ⟨hA, 1, le_rfl, pow_one A⟩

/-- Divisibility closure of `rootExponents S A` when `S` is closed under positive powers. -/
theorem dvd_mem_rootExponents_of_pow_closed {S : Set (Matrix ι ι R)}
    (hS : ∀ B ∈ S, ∀ m : ℕ, 1 ≤ m → B ^ m ∈ S) {A : Matrix ι ι R} {a b : ℕ}
    (ha : a ∈ rootExponents S A) (hb : 1 ≤ b) (hdvd : b ∣ a) : b ∈ rootExponents S A := by
  obtain ⟨ha1, B, hBS, hBa⟩ := ha
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, mul_zero] at ha1
    omega
  refine ⟨hb, B ^ m, hS B hBS m hm, ?_⟩
  rw [← pow_mul, mul_comm, hBa]

end Algebraic

section Topological
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] [TopologicalSpace R]

/-- The set of limits `L` of sequences `(B i)` in `S` satisfying `(B i) ^ (c i) = A` along a
strictly increasing exponent sequence `(c i)` with `1 ≤ c i`. -/
def rootLimits (S : Set (Matrix ι ι R)) (A : Matrix ι ι R) : Set (Matrix ι ι R) :=
  {L : Matrix ι ι R | ∃ (c : ℕ → ℕ) (B : ℕ → Matrix ι ι R),
    StrictMono c ∧ (∀ i, 1 ≤ c i) ∧ (∀ i, B i ∈ S) ∧ (∀ i, (B i) ^ (c i) = A) ∧
      Tendsto B atTop (𝓝 L)}

/-- Definitional expansion of `rootLimits`. -/
theorem rootLimits_def (S : Set (Matrix ι ι R)) (A : Matrix ι ι R) :
    rootLimits S A = {L : Matrix ι ι R | ∃ (c : ℕ → ℕ) (B : ℕ → Matrix ι ι R),
      StrictMono c ∧ (∀ i, 1 ≤ c i) ∧ (∀ i, B i ∈ S) ∧ (∀ i, (B i) ^ (c i) = A) ∧
        Tendsto B atTop (𝓝 L)} := rfl

@[simp, grind =]
theorem mem_rootLimits_iff {S : Set (Matrix ι ι R)} {A L : Matrix ι ι R} :
    L ∈ rootLimits S A ↔ ∃ (c : ℕ → ℕ) (B : ℕ → Matrix ι ι R),
      StrictMono c ∧ (∀ i, 1 ≤ c i) ∧ (∀ i, B i ∈ S) ∧ (∀ i, (B i) ^ (c i) = A) ∧
        Tendsto B atTop (𝓝 L) := Iff.rfl

/-- Characterization of `rootLimits` matching the explicit `range c ⊆ rootExponents S A`
and `range B ⊆ matrixRoots S A` specification. -/
theorem mem_rootLimits_iff_spec {S : Set (Matrix ι ι R)} {A L : Matrix ι ι R} :
    L ∈ rootLimits S A ↔ ∃ (c : ℕ → ℕ) (B : ℕ → Matrix ι ι R),
      StrictMono c ∧ Set.range c ⊆ rootExponents S A ∧ Set.range B ⊆ matrixRoots S A ∧
        (∀ i, (B i) ^ (c i) = A) ∧ Tendsto B atTop (𝓝 L) := by
  constructor
  · rintro ⟨c, B, hc_mono, hc1, hBS, hpow, hlim⟩
    refine ⟨c, B, hc_mono, ?_, ?_, hpow, hlim⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨hc1 i, B i, hBS i, hpow i⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨hBS i, c i, hc1 i, hpow i⟩
  · rintro ⟨c, B, hc_mono, hcr, hBr, hpow, hlim⟩
    refine ⟨c, B, hc_mono, ?_, ?_, hpow, hlim⟩
    · intro i
      exact (hcr ⟨i, rfl⟩).1
    · intro i
      exact (hBr ⟨i, rfl⟩).1

theorem rootLimits_mono {S T : Set (Matrix ι ι R)} (hST : S ⊆ T) (A : Matrix ι ι R) :
    rootLimits S A ⊆ rootLimits T A :=
  fun _ ⟨c, B, hc_mono, hc1, hBS, hpow, hlim⟩ ↦
    ⟨c, B, hc_mono, hc1, fun i ↦ hST (hBS i), hpow, hlim⟩

/-- A limit of roots constructed from any sequence `c : ℕ → ℕ` tending to `atTop` lies in
`rootLimits S A`, by extracting a strictly increasing subsequence. -/
theorem mem_rootLimits_of_tendsto_atTop {S : Set (Matrix ι ι R)} {A L : Matrix ι ι R}
    {c : ℕ → ℕ} {B : ℕ → Matrix ι ι R} (hc : Tendsto c atTop atTop) (hc1 : ∀ i, 1 ≤ c i)
    (hBS : ∀ i, B i ∈ S) (hpow : ∀ i, (B i) ^ (c i) = A) (hlim : Tendsto B atTop (𝓝 L)) :
    L ∈ rootLimits S A := by
  have hex : ∀ m : ℕ, ∃ k : ℕ, m < k ∧ c m < c k := fun m ↦
    ((eventually_gt_atTop m).and (hc.eventually (eventually_gt_atTop (c m)))).exists
  choose next hnext_gt hnext_c using hex
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ next prev)
  have hφ_succ : ∀ n, φ n < φ (n + 1) := fun n ↦ hnext_gt (φ n)
  have hcφ_succ : ∀ n, c (φ n) < c (φ (n + 1)) := fun n ↦ hnext_c (φ n)
  refine ⟨c ∘ φ, B ∘ φ, strictMono_nat_of_lt_succ hcφ_succ, fun n ↦ hc1 (φ n),
    fun n ↦ hBS (φ n), fun n ↦ hpow (φ n), ?_⟩
  exact hlim.comp (strictMono_nat_of_lt_succ hφ_succ).tendsto_atTop

/-- If `S` is closed in `Matrix ι ι R`, every limit in `rootLimits S A` belongs to `S`. -/
theorem mem_of_isClosed_of_mem_rootLimits {S : Set (Matrix ι ι R)} (hS : IsClosed S)
    {A L : Matrix ι ι R} (hL : L ∈ rootLimits S A) : L ∈ S := by
  obtain ⟨_, B, _, _, hBS, _, hlim⟩ := hL
  exact hS.mem_of_tendsto hlim (Eventually.of_forall hBS)

end Topological

/-- If `S` is compact and `rootExponents S A` is infinite, then `rootLimits S A`
is nonempty. -/
theorem rootLimits_nonempty_of_isCompact_of_infinite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Set (Matrix ι ι ℝ)} (hS : IsCompact S) {A : Matrix ι ι ℝ}
    (hinf : (rootExponents S A).Infinite) : (rootLimits S A).Nonempty := by
  have hgt : ∀ m : ℕ, ∃ k ∈ rootExponents S A, m < k := Set.infinite_iff_exists_gt.mp hinf
  choose next hnext_mem hnext_gt using hgt
  let c : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
  have hc_strict : StrictMono c := strictMono_nat_of_lt_succ fun k ↦ hnext_gt (c k)
  have hc_mem : ∀ k : ℕ, c k ∈ rootExponents S A := fun k ↦ by
    cases k with
    | zero => exact hnext_mem 0
    | succ k => exact hnext_mem (c k)
  choose B hBS hpow using fun i ↦ (hc_mem i).2
  obtain ⟨L, _, φ, hφ_mono, hlim⟩ := hS.tendsto_subseq hBS
  exact ⟨L, c ∘ φ, B ∘ φ, hc_strict.comp hφ_mono, fun i ↦ (hc_mem (φ i)).1,
    fun i ↦ hBS (φ i), fun i ↦ hpow (φ i), hlim⟩

end RootSets

/-! ### 3. Complex, real, and stochastic specializations and embedding bridges -/

section Specializations

section Complex
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P_ℂ(A)`: positive exponents `c ≥ 1` for which `A` has a complex `c`-th root. -/
def complexRootExponents (A : Matrix ι ι ℂ) : Set ℕ :=
  rootExponents Set.univ A

/-- Definitional expansion of `complexRootExponents`. -/
theorem complexRootExponents_def (A : Matrix ι ι ℂ) :
    complexRootExponents A = rootExponents Set.univ A := rfl

@[simp, grind =]
theorem mem_complexRootExponents {A : Matrix ι ι ℂ} {c : ℕ} :
    c ∈ complexRootExponents A ↔ 1 ≤ c ∧ ∃ B : Matrix ι ι ℂ, B ^ c = A := by
  simp [complexRootExponents_def]

/-- `R_ℂ(A)`: all complex `c`-th roots (`1 ≤ c`) of `A`. -/
def complexMatrixRoots (A : Matrix ι ι ℂ) : Set (Matrix ι ι ℂ) :=
  matrixRoots Set.univ A

/-- Definitional expansion of `complexMatrixRoots`. -/
theorem complexMatrixRoots_def (A : Matrix ι ι ℂ) :
    complexMatrixRoots A = matrixRoots Set.univ A := rfl

@[simp, grind =]
theorem mem_complexMatrixRoots {A B : Matrix ι ι ℂ} :
    B ∈ complexMatrixRoots A ↔ ∃ c : ℕ, 1 ≤ c ∧ B ^ c = A := by
  simp [complexMatrixRoots_def]

/-- `L_ℂ(A)`: limits of sequences of complex matrix roots of `A` with strictly increasing
exponents. -/
noncomputable def complexRootLimits (A : Matrix ι ι ℂ) : Set (Matrix ι ι ℂ) :=
  rootLimits Set.univ A

/-- Definitional expansion of `complexRootLimits`. -/
theorem complexRootLimits_def (A : Matrix ι ι ℂ) :
    complexRootLimits A = rootLimits Set.univ A := rfl

@[simp, grind =]
theorem mem_complexRootLimits {A L : Matrix ι ι ℂ} :
    L ∈ complexRootLimits A ↔ ∃ (c : ℕ → ℕ) (B : ℕ → Matrix ι ι ℂ),
      StrictMono c ∧ (∀ i, 1 ≤ c i) ∧ (∀ i, (B i) ^ (c i) = A) ∧ Tendsto B atTop (𝓝 L) := by
  simp [complexRootLimits_def]

theorem dvd_mem_complexRootExponents {A : Matrix ι ι ℂ} {a b : ℕ}
    (ha : a ∈ complexRootExponents A) (hb : 1 ≤ b) (hdvd : b ∣ a) :
    b ∈ complexRootExponents A :=
  dvd_mem_rootExponents_of_pow_closed (fun _ _ _ _ ↦ Set.mem_univ _) ha hb hdvd

/-- Every eigenvalue of `L ∈ complexRootLimits A` has modulus `1` or equals `0`. -/
theorem isRoot_charpoly_norm_eq_one_or_zero_of_mem_complexRootLimits {A L : Matrix ι ι ℂ}
    (hL : L ∈ complexRootLimits A) {nu : ℂ} (hnu : L.charpoly.IsRoot nu) :
    ‖nu‖ = 1 ∨ nu = 0 := by
  obtain ⟨c, B, hc_mono, _, hpow, hlim⟩ := mem_complexRootLimits.mp hL
  have hmem : nu ∈ L.charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic L).ne_zero).mpr hnu
  exact mem_roots_charpoly_eq_or_norm_eq_one_of_pow_eq hc_mono.tendsto_atTop hlim hpow hmem

end Complex

section RealAndStochastic
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `P_ℝ(A)`: positive exponents `c ≥ 1` for which `A` has a real `c`-th root. -/
def realRootExponents (A : Matrix ι ι ℝ) : Set ℕ :=
  rootExponents Set.univ A

/-- Definitional expansion of `realRootExponents`. -/
theorem realRootExponents_def (A : Matrix ι ι ℝ) :
    realRootExponents A = rootExponents Set.univ A := rfl

@[simp, grind =]
theorem mem_realRootExponents {A : Matrix ι ι ℝ} {c : ℕ} :
    c ∈ realRootExponents A ↔ 1 ≤ c ∧ ∃ B : Matrix ι ι ℝ, B ^ c = A := by
  simp [realRootExponents_def]

/-- `R_ℝ(A)`: all real `c`-th roots (`1 ≤ c`) of `A`. -/
def realMatrixRoots (A : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  matrixRoots Set.univ A

/-- Definitional expansion of `realMatrixRoots`. -/
theorem realMatrixRoots_def (A : Matrix ι ι ℝ) :
    realMatrixRoots A = matrixRoots Set.univ A := rfl

@[simp, grind =]
theorem mem_realMatrixRoots {A B : Matrix ι ι ℝ} :
    B ∈ realMatrixRoots A ↔ ∃ c : ℕ, 1 ≤ c ∧ B ^ c = A := by
  simp [realMatrixRoots_def]

/-- `L_ℝ(A)`: limits of sequences of real matrix roots of `A` with strictly increasing
exponents. -/
def realRootLimits (A : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  rootLimits Set.univ A

/-- Definitional expansion of `realRootLimits`. -/
theorem realRootLimits_def (A : Matrix ι ι ℝ) :
    realRootLimits A = rootLimits Set.univ A := rfl

@[simp, grind =]
theorem mem_realRootLimits {A L : Matrix ι ι ℝ} :
    L ∈ realRootLimits A ↔ ∃ (c : ℕ → ℕ) (B : ℕ → Matrix ι ι ℝ),
      StrictMono c ∧ (∀ i, 1 ≤ c i) ∧ (∀ i, (B i) ^ (c i) = A) ∧ Tendsto B atTop (𝓝 L) := by
  simp [realRootLimits_def]

theorem dvd_mem_realRootExponents {A : Matrix ι ι ℝ} {a b : ℕ}
    (ha : a ∈ realRootExponents A) (hb : 1 ≤ b) (hdvd : b ∣ a) :
    b ∈ realRootExponents A :=
  dvd_mem_rootExponents_of_pow_closed (fun _ _ _ _ ↦ Set.mem_univ _) ha hb hdvd

/-- `P_+(A)`: positive exponents `c ≥ 1` for which `A` has a row-stochastic `c`-th root. -/
def stochasticRootExponents (A : Matrix ι ι ℝ) : Set ℕ :=
  rootExponents (rowStochastic ℝ ι : Set (Matrix ι ι ℝ)) A

/-- Definitional expansion of `stochasticRootExponents`. -/
theorem stochasticRootExponents_def (A : Matrix ι ι ℝ) :
    stochasticRootExponents A = rootExponents (rowStochastic ℝ ι : Set (Matrix ι ι ℝ)) A := rfl

@[simp, grind =]
theorem mem_stochasticRootExponents {A : Matrix ι ι ℝ} {c : ℕ} :
    c ∈ stochasticRootExponents A ↔
      1 ≤ c ∧ ∃ B : Matrix ι ι ℝ, B ∈ rowStochastic ℝ ι ∧ B ^ c = A := by
  simp [stochasticRootExponents_def]

/-- `R_+(A)`: all row-stochastic `c`-th roots (`1 ≤ c`) of `A`. -/
def stochasticMatrixRoots (A : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  matrixRoots (rowStochastic ℝ ι : Set (Matrix ι ι ℝ)) A

/-- Definitional expansion of `stochasticMatrixRoots`. -/
theorem stochasticMatrixRoots_def (A : Matrix ι ι ℝ) :
    stochasticMatrixRoots A = matrixRoots (rowStochastic ℝ ι : Set (Matrix ι ι ℝ)) A := rfl

@[simp, grind =]
theorem mem_stochasticMatrixRoots {A B : Matrix ι ι ℝ} :
    B ∈ stochasticMatrixRoots A ↔
      B ∈ rowStochastic ℝ ι ∧ ∃ c : ℕ, 1 ≤ c ∧ B ^ c = A := by
  simp [stochasticMatrixRoots_def]

/-- `L_+(A)`: limits of sequences of row-stochastic roots of `A` with strictly increasing
exponents. -/
def stochasticRootLimits (A : Matrix ι ι ℝ) : Set (Matrix ι ι ℝ) :=
  rootLimits (rowStochastic ℝ ι : Set (Matrix ι ι ℝ)) A

/-- Definitional expansion of `stochasticRootLimits`. -/
theorem stochasticRootLimits_def (A : Matrix ι ι ℝ) :
    stochasticRootLimits A = rootLimits (rowStochastic ℝ ι : Set (Matrix ι ι ℝ)) A := rfl

@[simp, grind =]
theorem mem_stochasticRootLimits {A L : Matrix ι ι ℝ} :
    L ∈ stochasticRootLimits A ↔ ∃ (c : ℕ → ℕ) (B : ℕ → Matrix ι ι ℝ),
      StrictMono c ∧ (∀ i, 1 ≤ c i) ∧ (∀ i, B i ∈ rowStochastic ℝ ι) ∧
        (∀ i, (B i) ^ (c i) = A) ∧ Tendsto B atTop (𝓝 L) := by
  simp [stochasticRootLimits_def]

theorem stochasticRootExponents_subset_realRootExponents (A : Matrix ι ι ℝ) :
    stochasticRootExponents A ⊆ realRootExponents A :=
  rootExponents_mono (Set.subset_univ _) A

theorem stochasticMatrixRoots_subset_realMatrixRoots (A : Matrix ι ι ℝ) :
    stochasticMatrixRoots A ⊆ realMatrixRoots A :=
  matrixRoots_mono (Set.subset_univ _) A

theorem stochasticRootLimits_subset_realRootLimits (A : Matrix ι ι ℝ) :
    stochasticRootLimits A ⊆ realRootLimits A :=
  rootLimits_mono (Set.subset_univ _) A

theorem one_mem_stochasticRootExponents_of_mem {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) : 1 ∈ stochasticRootExponents A :=
  one_mem_rootExponents_of_mem hA

theorem self_mem_stochasticMatrixRoots_of_mem {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) : A ∈ stochasticMatrixRoots A :=
  self_mem_matrixRoots_of_mem hA

theorem mem_rowStochastic_of_nonempty_stochasticRootExponents {A : Matrix ι ι ℝ}
    (hne : (stochasticRootExponents A).Nonempty) : A ∈ rowStochastic ℝ ι := by
  obtain ⟨c, _, B, hB, rfl⟩ := hne
  exact pow_mem hB c

/-- Divisibility closure of `stochasticRootExponents A`. -/
theorem dvd_mem_stochasticRootExponents {A : Matrix ι ι ℝ} {a b : ℕ}
    (ha : a ∈ stochasticRootExponents A) (hb : 1 ≤ b) (hdvd : b ∣ a) :
    b ∈ stochasticRootExponents A :=
  dvd_mem_rootExponents_of_pow_closed (fun _ hB m _ ↦ pow_mem hB m) ha hb hdvd

end RealAndStochastic

/-- The set of row-stochastic matrices over `ℝ` is closed in `Matrix ι ι ℝ`. -/
theorem isClosed_rowStochastic (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsClosed (rowStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
  have hset : (rowStochastic ℝ ι : Set (Matrix ι ι ℝ)) =
      (⋂ (i : ι) (j : ι), {M : Matrix ι ι ℝ | 0 ≤ M i j}) ∩
        {M : Matrix ι ι ℝ | M *ᵥ 1 = 1} := by
    ext M
    simp [mem_rowStochastic]
  rw [hset]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const (continuous_id.matrix_elem i j)
  · exact isClosed_eq (continuous_id.matrix_mulVec continuous_const) continuous_const

/-- The set of row-stochastic matrices over `ℝ` is compact in `Matrix ι ι ℝ`. -/
theorem isCompact_rowStochastic (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsCompact (rowStochastic ℝ ι : Set (Matrix ι ι ℝ)) := by
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : ℝ)) (b := 1)).matrix
    (isClosed_rowStochastic ι) ?_
  intro M hM i j
  exact ⟨nonneg_of_mem_rowStochastic hM, le_one_of_mem_rowStochastic hM⟩

section RealAndStochasticLimits
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every limit of row-stochastic roots of `A` is itself row-stochastic. -/
theorem mem_rowStochastic_of_mem_stochasticRootLimits {A L : Matrix ι ι ℝ}
    (hL : L ∈ stochasticRootLimits A) : L ∈ rowStochastic ℝ ι :=
  mem_of_isClosed_of_mem_rootLimits (isClosed_rowStochastic ι) hL

/-- If `A` has row-stochastic roots of infinitely many orders, then `stochasticRootLimits A`
is nonempty. -/
theorem stochasticRootLimits_nonempty_of_infinite {A : Matrix ι ι ℝ}
    (hinf : (stochasticRootExponents A).Infinite) : (stochasticRootLimits A).Nonempty :=
  rootLimits_nonempty_of_isCompact_of_infinite (isCompact_rowStochastic ι) hinf

end RealAndStochasticLimits

section ComplexEmbedding
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma map_ofReal_pow (B : Matrix ι ι ℝ) (c : ℕ) :
    (B ^ c).map Complex.ofReal = (B.map Complex.ofReal) ^ c :=
  map_pow (RingHom.mapMatrix (m := ι) Complex.ofRealHom) B c

omit [Fintype ι] [DecidableEq ι] in
private lemma map_ofReal_injective :
    Function.Injective (fun M : Matrix ι ι ℝ ↦ M.map Complex.ofReal) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun M : Matrix ι ι ℂ ↦ M i j) h)

/-- Embedding bridge relating `realRootExponents` to `rootExponents` in `ℂ`. -/
theorem realRootExponents_eq_rootExponents_range (A : Matrix ι ι ℝ) :
    realRootExponents A =
      rootExponents (Set.range fun M : Matrix ι ι ℝ ↦ M.map Complex.ofReal)
        (A.map Complex.ofReal) := by
  ext c
  simp only [mem_realRootExponents, mem_rootExponents, Set.mem_range]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨B, rfl⟩
    exact ⟨B.map Complex.ofReal, ⟨B, rfl⟩, (map_ofReal_pow B c).symm⟩
  · rintro ⟨_, ⟨B, rfl⟩, hpow⟩
    exact ⟨B, map_ofReal_injective ((map_ofReal_pow B c).trans hpow)⟩

/-- Embedding bridge relating `stochasticRootExponents` to `rootExponents` in `ℂ`. -/
theorem stochasticRootExponents_eq_rootExponents_image (A : Matrix ι ι ℝ) :
    stochasticRootExponents A =
      rootExponents ((fun M : Matrix ι ι ℝ ↦ M.map Complex.ofReal) ''
        (rowStochastic ℝ ι : Set (Matrix ι ι ℝ))) (A.map Complex.ofReal) := by
  ext c
  simp only [mem_stochasticRootExponents, mem_rootExponents, Set.mem_image, SetLike.mem_coe]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨B, hB, rfl⟩
    exact ⟨B.map Complex.ofReal, ⟨B, hB, rfl⟩, (map_ofReal_pow B c).symm⟩
  · rintro ⟨_, ⟨B, hB, rfl⟩, hpow⟩
    exact ⟨B, hB, map_ofReal_injective ((map_ofReal_pow B c).trans hpow)⟩

theorem realRootExponents_subset_complexRootExponents (A : Matrix ι ι ℝ) :
    realRootExponents A ⊆ complexRootExponents (A.map Complex.ofReal) := by
  rw [realRootExponents_eq_rootExponents_range]
  exact rootExponents_mono (Set.subset_univ _) _

theorem mem_complexRootLimits_map_of_mem_realRootLimits {A L : Matrix ι ι ℝ}
    (hL : L ∈ realRootLimits A) :
    L.map Complex.ofReal ∈ complexRootLimits (A.map Complex.ofReal) := by
  obtain ⟨c, B, hc_mono, hc1, hpow, hlim⟩ := mem_realRootLimits.mp hL
  refine mem_complexRootLimits.mpr ⟨c, fun i ↦ (B i).map Complex.ofReal, hc_mono, hc1,
    fun i ↦ ?_, ?_⟩
  · rw [← map_ofReal_pow, hpow i]
  · exact (continuous_id.matrix_map Complex.continuous_ofReal).continuousAt.tendsto.comp hlim

theorem mem_complexRootLimits_map_of_mem_stochasticRootLimits {A L : Matrix ι ι ℝ}
    (hL : L ∈ stochasticRootLimits A) :
    L.map Complex.ofReal ∈ complexRootLimits (A.map Complex.ofReal) :=
  mem_complexRootLimits_map_of_mem_realRootLimits (stochasticRootLimits_subset_realRootLimits A hL)

theorem isRoot_charpoly_norm_eq_one_or_zero_of_mem_stochasticRootLimits {A L : Matrix ι ι ℝ}
    (hL : L ∈ stochasticRootLimits A) {nu : ℂ}
    (hnu : (L.map Complex.ofReal).charpoly.IsRoot nu) : ‖nu‖ = 1 ∨ nu = 0 :=
  isRoot_charpoly_norm_eq_one_or_zero_of_mem_complexRootLimits
    (mem_complexRootLimits_map_of_mem_stochasticRootLimits hL) hnu

end ComplexEmbedding

section PermSimilarity
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma reindex_pow_eq {R : Type*} [Semiring R] (σ : Equiv.Perm ι) (B : Matrix ι ι R)
    (c : ℕ) : (B.reindex σ σ) ^ c = (B ^ c).reindex σ σ :=
  (map_pow (Matrix.reindexRingEquiv R σ) B c).symm

private theorem isPermSimilar_rootExponents_subset_real {A₁ A₂ : Matrix ι ι ℝ}
    (h : IsPermSimilar A₁ A₂) : realRootExponents A₁ ⊆ realRootExponents A₂ := by
  obtain ⟨σ, rfl⟩ := h
  rintro c ⟨hc, B, _, rfl⟩
  exact ⟨hc, B.reindex σ σ, Set.mem_univ _, reindex_pow_eq σ B c⟩

/-- Permutation-similar real matrices have identical real root exponent sets. -/
theorem isPermSimilar_realRootExponents_eq {A₁ A₂ : Matrix ι ι ℝ} (h : IsPermSimilar A₁ A₂) :
    realRootExponents A₁ = realRootExponents A₂ :=
  Set.Subset.antisymm (isPermSimilar_rootExponents_subset_real h)
    (isPermSimilar_rootExponents_subset_real h.symm)

private theorem isPermSimilar_rootExponents_subset_stochastic {A₁ A₂ : Matrix ι ι ℝ}
    (h : IsPermSimilar A₁ A₂) : stochasticRootExponents A₁ ⊆ stochasticRootExponents A₂ := by
  obtain ⟨σ, rfl⟩ := h
  rintro c ⟨hc, B, hB, rfl⟩
  exact ⟨hc, B.reindex σ σ, reindex_mem_rowStochastic hB, reindex_pow_eq σ B c⟩

/-- Permutation-similar stochastic matrices have identical stochastic root exponent sets. -/
theorem isPermSimilar_stochasticRootExponents_eq {A₁ A₂ : Matrix ι ι ℝ}
    (h : IsPermSimilar A₁ A₂) : stochasticRootExponents A₁ = stochasticRootExponents A₂ :=
  Set.Subset.antisymm (isPermSimilar_rootExponents_subset_stochastic h)
    (isPermSimilar_rootExponents_subset_stochastic h.symm)

private theorem isPermSimilar_rootExponents_subset_complex {A₁ A₂ : Matrix ι ι ℂ}
    (h : IsPermSimilar A₁ A₂) : complexRootExponents A₁ ⊆ complexRootExponents A₂ := by
  obtain ⟨σ, rfl⟩ := h
  rintro c ⟨hc, B, _, rfl⟩
  exact ⟨hc, B.reindex σ σ, Set.mem_univ _, reindex_pow_eq σ B c⟩

/-- Permutation-similar complex matrices have identical complex root exponent sets. -/
theorem isPermSimilar_complexRootExponents_eq {A₁ A₂ : Matrix ι ι ℂ}
    (h : IsPermSimilar A₁ A₂) : complexRootExponents A₁ = complexRootExponents A₂ :=
  Set.Subset.antisymm (isPermSimilar_rootExponents_subset_complex h)
    (isPermSimilar_rootExponents_subset_complex h.symm)

/-- Reindexing along a permutation transfers limits of stochastic roots. -/
theorem mem_stochasticRootLimits_reindex_iff {A L : Matrix ι ι ℝ} (σ : Equiv.Perm ι) :
    L.reindex σ σ ∈ stochasticRootLimits (A.reindex σ σ) ↔ L ∈ stochasticRootLimits A := by
  have hcont : ∀ τ : Equiv.Perm ι, Continuous (fun M : Matrix ι ι ℝ ↦ M.reindex τ τ) :=
    fun τ ↦ continuous_matrix fun i j ↦ continuous_id.matrix_elem (τ.symm i) (τ.symm j)
  constructor
  · rintro ⟨c, B, hc_mono, hc1, hBS, hpow, hlim⟩
    refine mem_stochasticRootLimits.mpr ⟨c, fun i ↦ (B i).reindex σ.symm σ.symm, hc_mono, hc1,
      fun i ↦ reindex_mem_rowStochastic (hBS i), fun i ↦ ?_, ?_⟩
    · rw [reindex_pow_eq σ.symm (B i) (c i), hpow i]
      simp
    · have hsub : (fun i ↦ (B i).reindex σ.symm σ.symm) =
          (fun M : Matrix ι ι ℝ ↦ M.reindex σ.symm σ.symm) ∘ B := rfl
      rw [hsub]
      simpa using (hcont σ.symm).continuousAt.tendsto.comp hlim
  · rintro ⟨c, B, hc_mono, hc1, hBS, hpow, hlim⟩
    refine mem_stochasticRootLimits.mpr ⟨c, fun i ↦ (B i).reindex σ σ, hc_mono, hc1,
      fun i ↦ reindex_mem_rowStochastic (hBS i), fun i ↦ ?_, ?_⟩
    · rw [reindex_pow_eq σ (B i) (c i), hpow i]
    · exact (hcont σ).continuousAt.tendsto.comp hlim

end PermSimilarity

end Specializations

/-! ### 4. Infinitely divisible, arbitrarily finely divisible, and stationary distributions -/

section DivisibilityAndStationary

/-- A row-stochastic matrix `A` is infinitely divisible if it has a row-stochastic `c`-th root
for every positive integer `c ≥ 1`. -/
def IsInfinitelyDivisibleStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Prop :=
  A ∈ rowStochastic ℝ ι ∧ stochasticRootExponents A = posNat

/-- Definitional expansion of `IsInfinitelyDivisibleStochastic`. -/
theorem isInfinitelyDivisibleStochastic_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    IsInfinitelyDivisibleStochastic A ↔
      A ∈ rowStochastic ℝ ι ∧ stochasticRootExponents A = posNat := Iff.rfl

theorem isInfinitelyDivisibleStochastic_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} :
    IsInfinitelyDivisibleStochastic A ↔ stochasticRootExponents A = posNat :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨mem_rowStochastic_of_nonempty_stochasticRootExponents
    (h ▸ ⟨1, one_mem_posNat⟩), h⟩⟩

/-- A row-stochastic matrix `A` is arbitrarily finely divisible if
`stochasticRootExponents A` is infinite. -/
def IsArbitrarilyFinelyDivisible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : Prop :=
  A ∈ rowStochastic ℝ ι ∧ (stochasticRootExponents A).Infinite

/-- Definitional expansion of `IsArbitrarilyFinelyDivisible`. -/
theorem isArbitrarilyFinelyDivisible_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    IsArbitrarilyFinelyDivisible A ↔
      A ∈ rowStochastic ℝ ι ∧ (stochasticRootExponents A).Infinite := Iff.rfl

theorem isArbitrarilyFinelyDivisible_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} :
    IsArbitrarilyFinelyDivisible A ↔ (stochasticRootExponents A).Infinite :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨mem_rowStochastic_of_nonempty_stochasticRootExponents h.nonempty, h⟩⟩

theorem isArbitrarilyFinelyDivisible_of_isInfinitelyDivisibleStochastic {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : IsInfinitelyDivisibleStochastic A) :
    IsArbitrarilyFinelyDivisible A :=
  ⟨hA.1, hA.2 ▸ infinite_posNat⟩

theorem stochasticRootLimits_nonempty_of_isArbitrarilyFinelyDivisible {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : IsArbitrarilyFinelyDivisible A) :
    (stochasticRootLimits A).Nonempty :=
  stochasticRootLimits_nonempty_of_infinite hA.2

theorem isInfinitelyDivisibleStochastic_iff_of_isPermSimilar {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A₁ A₂ : Matrix ι ι ℝ} (h : IsPermSimilar A₁ A₂) :
    IsInfinitelyDivisibleStochastic A₁ ↔ IsInfinitelyDivisibleStochastic A₂ := by
  rw [isInfinitelyDivisibleStochastic_def, isInfinitelyDivisibleStochastic_def,
    h.mem_rowStochastic_iff, isPermSimilar_stochasticRootExponents_eq h]

theorem isArbitrarilyFinelyDivisible_iff_of_isPermSimilar {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A₁ A₂ : Matrix ι ι ℝ} (h : IsPermSimilar A₁ A₂) :
    IsArbitrarilyFinelyDivisible A₁ ↔ IsArbitrarilyFinelyDivisible A₂ := by
  rw [isArbitrarilyFinelyDivisible_def, isArbitrarilyFinelyDivisible_def,
    h.mem_rowStochastic_iff, isPermSimilar_stochasticRootExponents_eq h]

/-- A vector `w : ι → ℝ` is a stationary distribution vector for `A` if it is entrywise strictly
positive, sums to `1`, and satisfies `w ᵥ* A = w`. -/
def IsStationaryDist {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ w ᵥ* A = w

/-- Definitional expansion of `IsStationaryDist`. -/
theorem isStationaryDist_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (w : ι → ℝ) :
    IsStationaryDist A w ↔ (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧ w ᵥ* A = w := Iff.rfl

/-- Every irreducible row-stochastic matrix on a nonempty finite index type has a unique
stationary distribution vector. -/
theorem existsUnique_isStationaryDist_of_isIrreducible {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A ∈ rowStochastic ℝ ι) (hirr : A.IsIrreducible) :
    ∃! w : ι → ℝ, IsStationaryDist A w :=
  existsUnique_stationaryVec_of_isIrreducible_rowStochastic hA hirr

/-- Any stationary distribution vector for `A` is invariant under every natural power `A ^ c`. -/
theorem isStationaryDist_vecMul_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {w : ι → ℝ} (hw : IsStationaryDist A w) (c : ℕ) : w ᵥ* (A ^ c) = w := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ, ← vecMul_vecMul, ih, hw.2.2]

end DivisibilityAndStationary

/-! ### 5. Spectral invariants and multiplicity rearrangement matrix -/

section SpectralAndRearrangement

section SpectrumAndEigenspaces
variable {ι : Type*} [Fintype ι]

/-- `σ_*(A)`: the finite set of distinct nonzero complex eigenvalues of `A`. -/
noncomputable def nonzeroSpectrum [DecidableEq ι] (A : Matrix ι ι ℂ) : Finset ℂ :=
  A.charpoly.roots.toFinset.erase 0

/-- Definitional expansion of `nonzeroSpectrum`. -/
theorem nonzeroSpectrum_def [DecidableEq ι] (A : Matrix ι ι ℂ) :
    nonzeroSpectrum A = A.charpoly.roots.toFinset.erase 0 := rfl

@[simp, grind =]
theorem mem_nonzeroSpectrum [DecidableEq ι] {A : Matrix ι ι ℂ} {lam : ℂ} :
    lam ∈ nonzeroSpectrum A ↔ lam ≠ 0 ∧ A.charpoly.IsRoot lam := by
  rw [nonzeroSpectrum_def, Finset.mem_erase, Multiset.mem_toFinset,
    Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero]

theorem mem_nonzeroSpectrum_iff_hasEigenvalue [DecidableEq ι] {A : Matrix ι ι ℂ} {lam : ℂ} :
    lam ∈ nonzeroSpectrum A ↔ lam ≠ 0 ∧ Module.End.HasEigenvalue A.mulVecLin lam := by
  rw [mem_nonzeroSpectrum, Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_mulVecLin]

@[simp]
theorem nonzeroSpectrum_transpose [DecidableEq ι] (A : Matrix ι ι ℂ) :
    nonzeroSpectrum Aᵀ = nonzeroSpectrum A := by
  ext lam
  simp [Matrix.charpoly_transpose]

/-- `mult(λ, A)`: the algebraic multiplicity of `λ` as an eigenvalue of `A`. -/
noncomputable def algMult [DecidableEq ι] (lam : ℂ) (A : Matrix ι ι ℂ) : ℕ :=
  A.charpoly.rootMultiplicity lam

/-- Definitional expansion of `algMult`. -/
theorem algMult_def [DecidableEq ι] (lam : ℂ) (A : Matrix ι ι ℂ) :
    algMult lam A = A.charpoly.rootMultiplicity lam := rfl

theorem algMult_pos_iff [DecidableEq ι] {lam : ℂ} {A : Matrix ι ι ℂ} :
    0 < algMult lam A ↔ A.charpoly.IsRoot lam := by
  rw [algMult_def, Polynomial.rootMultiplicity_pos']
  simp [(Matrix.charpoly_monic A).ne_zero]

@[simp]
theorem algMult_transpose [DecidableEq ι] (lam : ℂ) (A : Matrix ι ι ℂ) :
    algMult lam Aᵀ = algMult lam A := by
  rw [algMult_def, algMult_def, Matrix.charpoly_transpose]

theorem sum_algMult_eq_card [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ∑ lam ∈ A.charpoly.roots.toFinset, algMult lam A = Fintype.card ι := by
  have hsum : ∑ lam ∈ A.charpoly.roots.toFinset, A.charpoly.roots.count lam =
      A.charpoly.roots.card :=
    Multiset.toFinset_sum_count_eq A.charpoly.roots
  have hroots : A.charpoly.roots.card = A.charpoly.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.charpoly)
  calc ∑ lam ∈ A.charpoly.roots.toFinset, algMult lam A
      = ∑ lam ∈ A.charpoly.roots.toFinset, A.charpoly.roots.count lam := by
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [algMult_def, Polynomial.count_roots]
    _ = A.charpoly.roots.card := hsum
    _ = A.charpoly.natDegree := hroots
    _ = Fintype.card ι := Matrix.charpoly_natDegree_eq_dim A

/-- `E(λ, A)`: the right generalized eigenspace of `A` corresponding to `λ`. -/
def rightGenEigenspace (lam : ℂ) (A : Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) :=
  Module.End.maxGenEigenspace A.mulVecLin lam

/-- Definitional expansion of `rightGenEigenspace`. -/
theorem rightGenEigenspace_def (lam : ℂ) (A : Matrix ι ι ℂ) :
    rightGenEigenspace lam A = Module.End.maxGenEigenspace A.mulVecLin lam := rfl

theorem finrank_rightGenEigenspace_eq_algMult [DecidableEq ι] (lam : ℂ) (A : Matrix ι ι ℂ) :
    Module.finrank ℂ (rightGenEigenspace lam A) = algMult lam A :=
  Matrix.finrank_maxGenEigenspace_eq_rootMultiplicity A lam

theorem mem_rightGenEigenspace_of_mulVec_eq_smul {lam : ℂ} {A : Matrix ι ι ℂ} {v : ι → ℂ}
    (hv : A *ᵥ v = lam • v) : v ∈ rightGenEigenspace lam A :=
  Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hv)

/-- `E_ℓ(λ, A)`: the left generalized eigenspace of `A` corresponding to `λ`, realized as the
right generalized eigenspace of `Aᵀ`. -/
def leftGenEigenspace (lam : ℂ) (A : Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) :=
  Module.End.maxGenEigenspace Aᵀ.mulVecLin lam

/-- Definitional expansion of `leftGenEigenspace`. -/
theorem leftGenEigenspace_def (lam : ℂ) (A : Matrix ι ι ℂ) :
    leftGenEigenspace lam A = Module.End.maxGenEigenspace Aᵀ.mulVecLin lam := rfl

theorem leftGenEigenspace_eq_rightGenEigenspace_transpose (lam : ℂ) (A : Matrix ι ι ℂ) :
    leftGenEigenspace lam A = rightGenEigenspace lam Aᵀ := rfl

theorem finrank_leftGenEigenspace_eq_algMult [DecidableEq ι] (lam : ℂ) (A : Matrix ι ι ℂ) :
    Module.finrank ℂ (leftGenEigenspace lam A) = algMult lam A := by
  rw [leftGenEigenspace_eq_rightGenEigenspace_transpose, finrank_rightGenEigenspace_eq_algMult,
    algMult_transpose]

theorem mem_leftGenEigenspace_of_vecMul_eq_smul {lam : ℂ} {A : Matrix ι ι ℂ} {v : ι → ℂ}
    (hv : v ᵥ* A = lam • v) : v ∈ leftGenEigenspace lam A :=
  Module.End.eigenspace_le_maxGenEigenspace
    (Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.mulVec_transpose] using hv))

/-- Dimension of the intersection `E(λ, A) ∩ E(ν, L)` of right generalized eigenspaces. -/
noncomputable def genEigenspaceInterDim (A L : Matrix ι ι ℂ) (lam nu : ℂ) : ℕ :=
  Module.finrank ℂ ↥(rightGenEigenspace lam A ⊓ rightGenEigenspace nu L)

/-- Definitional expansion of `genEigenspaceInterDim`. -/
theorem genEigenspaceInterDim_def (A L : Matrix ι ι ℂ) (lam nu : ℂ) :
    genEigenspaceInterDim A L lam nu =
      Module.finrank ℂ ↥(rightGenEigenspace lam A ⊓ rightGenEigenspace nu L) := rfl

theorem genEigenspaceInterDim_le_algMult_left [DecidableEq ι] (A L : Matrix ι ι ℂ)
    (lam nu : ℂ) : genEigenspaceInterDim A L lam nu ≤ algMult lam A := by
  rw [genEigenspaceInterDim_def, ← finrank_rightGenEigenspace_eq_algMult lam A]
  exact Submodule.finrank_mono inf_le_left

theorem genEigenspaceInterDim_le_algMult_right [DecidableEq ι] (A L : Matrix ι ι ℂ)
    (lam nu : ℂ) : genEigenspaceInterDim A L lam nu ≤ algMult nu L := by
  rw [genEigenspaceInterDim_def, ← finrank_rightGenEigenspace_eq_algMult nu L]
  exact Submodule.finrank_mono inf_le_right

theorem genEigenspaceInterDim_conj_ofReal (A L : Matrix ι ι ℝ) (lam nu : ℂ) :
    genEigenspaceInterDim (A.map Complex.ofReal) (L.map Complex.ofReal) lam nu =
      genEigenspaceInterDim (A.map Complex.ofReal) (L.map Complex.ofReal) (star lam) (star nu) :=
  Matrix.finrank_maxGenEigenspace_inter_conj A L lam nu

/-- The multiplicity rearrangement matrix `M` for `(A, L)` indexed by `nonzeroSpectrum A` and
`nonzeroSpectrum L`, with entries `M[λ, ν] = dim (E(λ, A) ∩ E(ν, L))`. -/
noncomputable def multRearrangement [DecidableEq ι] (A L : Matrix ι ι ℂ) :
    Matrix (nonzeroSpectrum A) (nonzeroSpectrum L) ℕ :=
  Matrix.of fun lam nu ↦ genEigenspaceInterDim A L lam.1 nu.1

/-- Definitional expansion of `multRearrangement`. -/
theorem multRearrangement_def [DecidableEq ι] (A L : Matrix ι ι ℂ) :
    multRearrangement A L = Matrix.of fun lam nu ↦ genEigenspaceInterDim A L lam.1 nu.1 := rfl

@[simp, grind =]
theorem multRearrangement_apply [DecidableEq ι] (A L : Matrix ι ι ℂ)
    (lam : nonzeroSpectrum A) (nu : nonzeroSpectrum L) :
    multRearrangement A L lam nu = genEigenspaceInterDim A L lam.1 nu.1 := rfl

/-- The left multiplicity rearrangement matrix for `(A, L)` with entries
`dim (E_ℓ(λ, A) ∩ E_ℓ(ν, L))`. -/
noncomputable def leftMultRearrangement [DecidableEq ι] (A L : Matrix ι ι ℂ) :
    Matrix (nonzeroSpectrum A) (nonzeroSpectrum L) ℕ :=
  Matrix.of fun lam nu ↦
    Module.finrank ℂ ↥(leftGenEigenspace lam.1 A ⊓ leftGenEigenspace nu.1 L)

/-- Definitional expansion of `leftMultRearrangement`. -/
theorem leftMultRearrangement_def [DecidableEq ι] (A L : Matrix ι ι ℂ) :
    leftMultRearrangement A L =
      Matrix.of fun lam nu ↦
        Module.finrank ℂ ↥(leftGenEigenspace lam.1 A ⊓ leftGenEigenspace nu.1 L) := rfl

@[simp, grind =]
theorem leftMultRearrangement_apply [DecidableEq ι] (A L : Matrix ι ι ℂ)
    (lam : nonzeroSpectrum A) (nu : nonzeroSpectrum L) :
    leftMultRearrangement A L lam nu =
      Module.finrank ℂ ↥(leftGenEigenspace lam.1 A ⊓ leftGenEigenspace nu.1 L) := rfl

theorem leftMultRearrangement_eq_genEigenspaceInterDim_transpose [DecidableEq ι]
    (A L : Matrix ι ι ℂ) (lam : nonzeroSpectrum A) (nu : nonzeroSpectrum L) :
    leftMultRearrangement A L lam nu = genEigenspaceInterDim Aᵀ Lᵀ lam.1 nu.1 := rfl

end SpectrumAndEigenspaces

end SpectralAndRearrangement

end Papers.arxiv_2409_11125
