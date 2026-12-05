module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Rodrigues Ferreira, Artur Nicolau,
   "Mixing and ergodicity of compositions of inner functions", arXiv:2405.06411,
   https://arxiv.org/abs/2405.06411, DOI: https://doi.org/10.3934/dcds.2024157. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import PaperLib.NumberTheory.Equidistribution.WeylCriterion
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Core Definitions for Non-Autonomous Inner Function Dynamics

Foundational definitions and structural lemmas for
*Mixing and ergodicity of compositions of inner functions* (`arXiv:2405.06411`):

- Non-autonomous forward compositions $T_n = f_{n-1} \circ \dots \circ f_0$ (`nonautonomousComp`)
  and block compositions $G_m^n = g_{n-1} \circ \dots \circ g_m$ (`nonautonomousBlock`).
- Berend–Bergelson non-autonomous ergodicity (`IsErgodicSeq`) and mixing (`IsMixingSeq`),
  usual mixing (`IsUsualMixingSeq`), and recurrence (`IsRecurrentSeq`).
- Inner function compositions (`innerCompSeq`, `innerCompBlock`), boundary extensions
  (`innerBoundarySeq`), and contracting sequences (`IsContractingInnerSeq`), with chain rule,
  inner-function closure, and measure-preservation properties on `Complex.unitCircleMeasure`.
- Equidistribution on the unit circle (`IsEquidistributedOnCircle`) and Weyl's criterion
  (`isEquidistributedOnCircle_iff_tendsto_pow_avg`).

## Main declarations

- `Papers.«arxiv-2405.06411».nonautonomousComp`,
  `Papers.«arxiv-2405.06411».nonautonomousBlock`
- `Papers.«arxiv-2405.06411».IsErgodicSeq`, `Papers.«arxiv-2405.06411».IsMixingSeq`,
  `Papers.«arxiv-2405.06411».IsUsualMixingSeq`, `Papers.«arxiv-2405.06411».IsRecurrentSeq`
- `Papers.«arxiv-2405.06411».innerCompSeq`, `Papers.«arxiv-2405.06411».innerCompBlock`,
  `Papers.«arxiv-2405.06411».innerBoundarySeq`, `Papers.«arxiv-2405.06411».IsContractingInnerSeq`
- `Papers.«arxiv-2405.06411».IsEquidistributedOnCircle`,
  `Papers.«arxiv-2405.06411».isEquidistributedOnCircle_iff_tendsto_pow_avg`

## Source correspondence

- `\label{def:mixergod}`: `IsErgodicSeq`, `IsMixingSeq`.
- `\label{notation}`: `nonautonomousComp`, `nonautonomousBlock`, `innerCompSeq`,
  `innerCompBlock`, `innerBoundarySeq`.
- `\label{sec:intro}` (contracting sequences & recurrence): `IsContractingInnerSeq`,
  `IsRecurrentSeq`.
- `\label{sec:prelims}` (equidistribution & Weyl's criterion): `IsEquidistributedOnCircle`,
  `isEquidistributedOnCircle_iff_tendsto_pow_avg`.
- `\label{sec:usual}` (usual mixing): `IsUsualMixingSeq`.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2405_06411

/-! ### Non-Autonomous Compositions and Block Compositions -/

section NonautonomousCompositions

variable {X : Type*}

/-- Non-autonomous forward composition `T_n = f_{n-1} ∘ ⋯ ∘ f_0`, with `T_0 = id`. -/
def nonautonomousComp (f : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | n + 1 => f n ∘ nonautonomousComp f n

@[simp, grind =]
theorem nonautonomousComp_zero (f : ℕ → X → X) : nonautonomousComp f 0 = id := rfl

@[simp, grind =]
theorem nonautonomousComp_succ (f : ℕ → X → X) (n : ℕ) :
    nonautonomousComp f (n + 1) = f n ∘ nonautonomousComp f n := rfl

/-- Non-autonomous block composition `G_m^n = f_{n-1} ∘ ⋯ ∘ f_m` for `m ≤ n`, and `id` for
`n ≤ m`. -/
def nonautonomousBlock (f : ℕ → X → X) (m n : ℕ) : X → X :=
  Nat.recOn (n - m) id fun k acc ↦ f (m + k) ∘ acc

@[simp, grind =]
theorem nonautonomousBlock_of_le (f : ℕ → X → X) {m n : ℕ} (hmn : n ≤ m) :
    nonautonomousBlock f m n = id := by
  simp [nonautonomousBlock, Nat.sub_eq_zero_of_le hmn]

theorem nonautonomousBlock_self (f : ℕ → X → X) (m : ℕ) :
    nonautonomousBlock f m m = id :=
  nonautonomousBlock_of_le f le_rfl

theorem nonautonomousBlock_succ_right (f : ℕ → X → X) {m n : ℕ} (hmn : m ≤ n) :
    nonautonomousBlock f m (n + 1) = f n ∘ nonautonomousBlock f m n := by
  have hsub : n + 1 - m = (n - m) + 1 := by omega
  have hadd : m + (n - m) = n := by omega
  simp [nonautonomousBlock, hsub, hadd]

@[simp, grind =]
theorem nonautonomousBlock_succ_self (f : ℕ → X → X) (m : ℕ) :
    nonautonomousBlock f m (m + 1) = f m := by
  rw [nonautonomousBlock_succ_right f le_rfl, nonautonomousBlock_self, Function.comp_id]

@[simp, grind =]
theorem nonautonomousBlock_zero (f : ℕ → X → X) (n : ℕ) :
    nonautonomousBlock f 0 n = nonautonomousComp f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [nonautonomousBlock_succ_right f (Nat.zero_le n), ih, nonautonomousComp_succ]

theorem nonautonomousBlock_comp_nonautonomousBlock (f : ℕ → X → X) {m k n : ℕ}
    (hmk : m ≤ k) (hkn : k ≤ n) :
    nonautonomousBlock f k n ∘ nonautonomousBlock f m k = nonautonomousBlock f m n := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
      rw [nonautonomousBlock_succ_right f hkn, nonautonomousBlock_succ_right f (hmk.trans hkn),
        Function.comp_assoc, ih]

theorem nonautonomousBlock_comp_nonautonomousComp (f : ℕ → X → X) {m n : ℕ} (hmn : m ≤ n) :
    nonautonomousBlock f m n ∘ nonautonomousComp f m = nonautonomousComp f n := by
  simpa using nonautonomousBlock_comp_nonautonomousBlock f (Nat.zero_le m) hmn

end NonautonomousCompositions

/-! ### Ergodic, Mixing, Usual-Mixing, and Recurrent Sequences -/

section DynamicalProperties

variable {X : Type*} [MeasurableSpace X]

/-- A sequence of transformations `T_n` (`n ≥ 1`) on `(X, μ)` is ergodic in the sense of Berend
and Bergelson if Cesàro averages `N⁻¹ ∑_{n=1}^N φ ∘ T_n` converge in `L^2(μ)` to `∫ φ dμ` for
every `φ ∈ L^2(μ)`. -/
def IsErgodicSeq (μ : Measure X) (T : ℕ → X → X) : Prop :=
  ∀ φ : X → ℂ, MemLp φ 2 μ →
    Tendsto (fun N : ℕ ↦
      ∫ x, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (T n x) - ∫ y, φ y ∂μ‖ ^ 2 ∂μ)
      atTop (𝓝 0)

theorem isErgodicSeq_def (μ : Measure X) (T : ℕ → X → X) :
    IsErgodicSeq μ T =
      (∀ φ : X → ℂ, MemLp φ 2 μ →
        Tendsto (fun N : ℕ ↦
          ∫ x, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, φ (T n x) - ∫ y, φ y ∂μ‖ ^ 2 ∂μ)
          atTop (𝓝 0)) := rfl

/-- A sequence of transformations `T_n` (`n ≥ 1`) on `(X, μ)` is mixing in the sense of Berend
and Bergelson if every subsequence `k ↦ T (sub k)` (`sub : ℕ → ℕ` strictly increasing with
`1 ≤ sub k`) is ergodic. -/
def IsMixingSeq (μ : Measure X) (T : ℕ → X → X) : Prop :=
  ∀ sub : ℕ → ℕ, StrictMono sub → (∀ k, 1 ≤ sub k) →
    IsErgodicSeq μ (fun k ↦ T (sub (k - 1)))

theorem isMixingSeq_def (μ : Measure X) (T : ℕ → X → X) :
    IsMixingSeq μ T =
      (∀ sub : ℕ → ℕ, StrictMono sub → (∀ k, 1 ≤ sub k) →
        IsErgodicSeq μ (fun k ↦ T (sub (k - 1)))) := rfl

/-- Any mixing sequence is in particular ergodic (taking the full subsequence `n ↦ n + 1`). -/
theorem IsMixingSeq.isErgodicSeq {μ : Measure X} {T : ℕ → X → X} (hT : IsMixingSeq μ T) :
    IsErgodicSeq μ T := by
  have hsub := hT (fun k ↦ k + 1) (fun _ _ h ↦ Nat.add_lt_add_right h 1) (fun _ ↦ by omega)
  intro φ hφ
  refine (hsub φ hφ).congr fun N ↦ ?_
  have hsum : ∀ x, ∑ n ∈ Finset.Icc 1 N, φ (T (n - 1 + 1) x) =
      ∑ n ∈ Finset.Icc 1 N, φ (T n x) := fun x ↦
    Finset.sum_congr rfl fun n hn ↦ by
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hidx : n - 1 + 1 = n := by omega
      rw [hidx]
  simp_rw [hsum]

/-- Almost-everywhere congruence invariance of `IsErgodicSeq`. -/
theorem isErgodicSeq_congr_ae {μ : Measure X} {T S : ℕ → X → X}
    (hae : ∀ n, 1 ≤ n → T n =ᵐ[μ] S n) :
    IsErgodicSeq μ T ↔ IsErgodicSeq μ S := by
  suffices h : ∀ {A B : ℕ → X → X},
      (∀ n, 1 ≤ n → A n =ᵐ[μ] B n) → IsErgodicSeq μ A → IsErgodicSeq μ B from
    ⟨h hae, h fun n hn ↦ (hae n hn).symm⟩
  intro A B hab hA φ hφ
  refine (hA φ hφ).congr fun N ↦ integral_congr_ae ?_
  have hall : ∀ᵐ x ∂μ, ∀ n ∈ Finset.Icc 1 N, A n x = B n x :=
    ae_ball_iff (Finset.countable_toSet _) |>.mpr fun n hn ↦ hab n (Finset.mem_Icc.mp hn).1
  filter_upwards [hall] with x hx
  have hsum : ∑ n ∈ Finset.Icc 1 N, φ (A n x) = ∑ n ∈ Finset.Icc 1 N, φ (B n x) :=
    Finset.sum_congr rfl fun n hn ↦ by rw [hx n hn]
  rw [hsum]

/-- A sequence of transformations `T_n` on `(X, μ)` is mixing in the usual sense if
`μ (A ∩ T_n⁻¹(B)) → μ(A) * μ(B)` for all measurable sets `A, B`. -/
def IsUsualMixingSeq (μ : Measure X) (T : ℕ → X → X) : Prop :=
  ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
    Tendsto (fun n : ℕ ↦ μ (A ∩ T n ⁻¹' B)) atTop (𝓝 (μ A * μ B))

theorem isUsualMixingSeq_def (μ : Measure X) (T : ℕ → X → X) :
    IsUsualMixingSeq μ T =
      (∀ A B : Set X, MeasurableSet A → MeasurableSet B →
        Tendsto (fun n : ℕ ↦ μ (A ∩ T n ⁻¹' B)) atTop (𝓝 (μ A * μ B))) := rfl

/-- Almost-everywhere congruence invariance of `IsUsualMixingSeq`. -/
theorem isUsualMixingSeq_congr_ae {μ : Measure X} {T S : ℕ → X → X}
    (hae : ∀ n, T n =ᵐ[μ] S n) :
    IsUsualMixingSeq μ T ↔ IsUsualMixingSeq μ S := by
  suffices h : ∀ {A B : ℕ → X → X},
      (∀ n, A n =ᵐ[μ] B n) → IsUsualMixingSeq μ A → IsUsualMixingSeq μ B from
    ⟨h hae, h fun n ↦ (hae n).symm⟩
  intro A B hab hA E F hE hF
  refine (hA E F hE hF).congr fun n ↦ measure_congr ?_
  filter_upwards [hab n] with x hx
  simp [Set.mem_inter_iff, Set.mem_preimage, hx]

/-- A sequence of transformations `T_n` on `(X, μ)` is recurrent if for every measurable set `A`,
`μ`-almost every `x ∈ A` returns to `A` along infinitely many indices `n`. -/
def IsRecurrentSeq (μ : Measure X) (T : ℕ → X → X) : Prop :=
  ∀ A : Set X, MeasurableSet A → ∀ᵐ x ∂μ, x ∈ A → ∃ᶠ n in atTop, T n x ∈ A

theorem isRecurrentSeq_def (μ : Measure X) (T : ℕ → X → X) :
    IsRecurrentSeq μ T =
      (∀ A : Set X, MeasurableSet A → ∀ᵐ x ∂μ, x ∈ A → ∃ᶠ n in atTop, T n x ∈ A) := rfl

end DynamicalProperties

/-! ### Inner Function Compositions, Boundary Maps, and Contracting Sequences -/

section InnerCompositions

/-- Forward composition `G_n = g_{n-1} ∘ ⋯ ∘ g_0` of inner functions (`G_0 = id`). -/
def innerCompSeq (g : ℕ → ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  nonautonomousComp g n

/-- Block composition `G_m^n = g_{n-1} ∘ ⋯ ∘ g_m` of inner functions (`m ≤ n`). -/
def innerCompBlock (g : ℕ → ℂ → ℂ) (m n : ℕ) : ℂ → ℂ :=
  nonautonomousBlock g m n

/-- Radial boundary extension `\hat{G}_n = innerRadialMap (innerCompSeq g n)` on `unitCircleSet`. -/
def innerBoundarySeq (g : ℕ → ℂ → ℂ) (n : ℕ) : ℂ → ℂ :=
  Complex.innerRadialMap (innerCompSeq g n)

theorem innerBoundarySeq_def (g : ℕ → ℂ → ℂ) (n : ℕ) :
    innerBoundarySeq g n = Complex.innerRadialMap (innerCompSeq g n) := rfl

theorem innerBoundarySeq_apply (g : ℕ → ℂ → ℂ) (n : ℕ) (ξ : ℂ) :
    innerBoundarySeq g n ξ = Complex.innerRadialMap (innerCompSeq g n) ξ := rfl

/-- A sequence `{g_n}` of inner functions fixing `0` is contracting if `G_n → 0` locally
uniformly on the open unit disc `ball (0 : ℂ) 1`. -/
def IsContractingInnerSeq (g : ℕ → ℂ → ℂ) : Prop :=
  TendstoLocallyUniformlyOn (innerCompSeq g) (fun _ ↦ 0) atTop (ball (0 : ℂ) 1)

theorem isContractingInnerSeq_def (g : ℕ → ℂ → ℂ) :
    IsContractingInnerSeq g =
      TendstoLocallyUniformlyOn (innerCompSeq g) (fun _ ↦ 0) atTop (ball (0 : ℂ) 1) := rfl

@[simp, grind =]
theorem innerCompSeq_zero (g : ℕ → ℂ → ℂ) : innerCompSeq g 0 = id := rfl

@[simp, grind =]
theorem innerCompSeq_succ (g : ℕ → ℂ → ℂ) (n : ℕ) :
    innerCompSeq g (n + 1) = g n ∘ innerCompSeq g n := rfl

@[simp, grind =]
theorem innerCompBlock_self (g : ℕ → ℂ → ℂ) (m : ℕ) :
    innerCompBlock g m m = id :=
  nonautonomousBlock_self g m

theorem innerCompBlock_succ_right (g : ℕ → ℂ → ℂ) {m n : ℕ} (hmn : m ≤ n) :
    innerCompBlock g m (n + 1) = g n ∘ innerCompBlock g m n :=
  nonautonomousBlock_succ_right g hmn

@[simp, grind =]
theorem innerCompBlock_succ_self (g : ℕ → ℂ → ℂ) (m : ℕ) :
    innerCompBlock g m (m + 1) = g m :=
  nonautonomousBlock_succ_self g m

@[simp, grind =]
theorem innerCompBlock_zero (g : ℕ → ℂ → ℂ) (n : ℕ) :
    innerCompBlock g 0 n = innerCompSeq g n :=
  nonautonomousBlock_zero g n

theorem innerCompBlock_comp_innerCompBlock (g : ℕ → ℂ → ℂ) {m k n : ℕ}
    (hmk : m ≤ k) (hkn : k ≤ n) :
    innerCompBlock g k n ∘ innerCompBlock g m k = innerCompBlock g m n :=
  nonautonomousBlock_comp_nonautonomousBlock g hmk hkn

theorem innerCompBlock_comp_innerCompSeq (g : ℕ → ℂ → ℂ) {m n : ℕ} (hmn : m ≤ n) :
    innerCompBlock g m n ∘ innerCompSeq g m = innerCompSeq g n :=
  nonautonomousBlock_comp_nonautonomousComp g hmn

/-- Every forward composition `innerCompSeq g n` of inner functions is an inner function. -/
theorem isInnerFunction_innerCompSeq {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (n : ℕ) :
    Complex.IsInnerFunction (innerCompSeq g n) := by
  induction n with
  | zero => exact Complex.isInnerFunction_id
  | succ n ih => exact (hg n).comp ih

/-- Every block composition `innerCompBlock g m n` of inner functions is an inner function. -/
theorem isInnerFunction_innerCompBlock {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (m n : ℕ) :
    Complex.IsInnerFunction (innerCompBlock g m n) := by
  by_cases hmn : m ≤ n
  · induction n, hmn using Nat.le_induction with
    | base => simpa using Complex.isInnerFunction_id
    | succ n hmn ih =>
        rw [innerCompBlock_succ_right g hmn]
        exact (hg n).comp ih
  · rw [innerCompBlock, nonautonomousBlock_of_le g (Nat.le_of_not_ge hmn)]
    exact Complex.isInnerFunction_id

@[simp, grind =]
theorem innerCompSeq_apply_zero {g : ℕ → ℂ → ℂ} (hg0 : ∀ n, g n 0 = 0) (n : ℕ) :
    innerCompSeq g n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih, hg0 n]

@[simp, grind =]
theorem innerCompBlock_apply_zero {g : ℕ → ℂ → ℂ} (hg0 : ∀ n, g n 0 = 0) (m n : ℕ) :
    innerCompBlock g m n 0 = 0 := by
  by_cases hmn : m ≤ n
  · induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih => rw [innerCompBlock_succ_right g hmn, Function.comp_apply, ih, hg0 n]
  · simp [innerCompBlock, nonautonomousBlock_of_le g (Nat.le_of_not_ge hmn)]

/-- Every boundary composition `innerBoundarySeq g n` preserves `Complex.unitCircleMeasure` when
each `g k` is an inner function fixing `0`. -/
theorem measurePreserving_innerBoundarySeq {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0) (n : ℕ) :
    MeasurePreserving (innerBoundarySeq g n)
      Complex.unitCircleMeasure Complex.unitCircleMeasure :=
  (isInnerFunction_innerCompSeq hg n).measurePreserving_innerRadialMap_of_apply_zero
    (innerCompSeq_apply_zero hg0 n)

/-- Almost-everywhere boundary factorization `\hat{G}_n = \hat{G}_m^n ∘ \hat{G}_m` for `m ≤ n`. -/
theorem ae_innerBoundarySeq_eq_comp {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) {m n : ℕ} (hmn : m ≤ n) :
    innerBoundarySeq g n =ᵐ[Complex.unitCircleMeasure]
      Complex.innerRadialMap (innerCompBlock g m n) ∘ innerBoundarySeq g m := by
  have hcomp : innerCompSeq g n = innerCompBlock g m n ∘ innerCompSeq g m :=
    (innerCompBlock_comp_innerCompSeq g hmn).symm
  rw [innerBoundarySeq, hcomp]
  exact (isInnerFunction_innerCompSeq hg m).ae_innerRadialMap_comp
    (isInnerFunction_innerCompBlock hg m n).isBoundedHolomorphicOn

/-- Chain rule for `(G_n)'(0)`:
`deriv (innerCompSeq g n) 0 = ∏ k ∈ Finset.range n, deriv (g k) 0`. -/
theorem deriv_innerCompSeq_zero {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0) (n : ℕ) :
    deriv (innerCompSeq g n) 0 = ∏ k ∈ Finset.range n, deriv (g k) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
      have hd1 : DifferentiableAt ℂ (g n) (innerCompSeq g n 0) := by
        rw [innerCompSeq_apply_zero hg0 n]
        exact (hg n).differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)
      have hd2 : DifferentiableAt ℂ (innerCompSeq g n) 0 :=
        (isInnerFunction_innerCompSeq hg n).differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds h0)
      rw [innerCompSeq_succ, deriv_comp 0 hd1 hd2, innerCompSeq_apply_zero hg0 n, ih,
        Finset.prod_range_succ, mul_comm]

/-- Chain rule for `(G_m^n)'(0)`:
`deriv (innerCompBlock g m n) 0 = ∏ k ∈ Finset.Ico m n, deriv (g k) 0` for `m ≤ n`. -/
theorem deriv_innerCompBlock_zero {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0) {m n : ℕ} (hmn : m ≤ n) :
    deriv (innerCompBlock g m n) 0 = ∏ k ∈ Finset.Ico m n, deriv (g k) 0 := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
      have hd1 : DifferentiableAt ℂ (g n) (innerCompBlock g m n 0) := by
        rw [innerCompBlock_apply_zero hg0 m n]
        exact (hg n).differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)
      have hd2 : DifferentiableAt ℂ (innerCompBlock g m n) 0 :=
        (isInnerFunction_innerCompBlock hg m n).differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds h0)
      rw [innerCompBlock_succ_right g hmn, deriv_comp 0 hd1 hd2, innerCompBlock_apply_zero hg0 m n,
        ih, Finset.prod_Ico_succ_top hmn, mul_comm]

/-- Multiplicative splitting `(G_m^n)'(0) * (G_m)'(0) = (G_n)'(0)` for `m ≤ n`. -/
theorem deriv_innerCompBlock_mul_deriv_innerCompSeq_zero {g : ℕ → ℂ → ℂ}
    (hg : ∀ n, Complex.IsInnerFunction (g n)) (hg0 : ∀ n, g n 0 = 0) {m n : ℕ} (hmn : m ≤ n) :
    deriv (innerCompBlock g m n) 0 * deriv (innerCompSeq g m) 0 = deriv (innerCompSeq g n) 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hd1 : DifferentiableAt ℂ (innerCompBlock g m n) (innerCompSeq g m 0) := by
    rw [innerCompSeq_apply_zero hg0 m]
    exact (isInnerFunction_innerCompBlock hg m n).differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds h0)
  have hd2 : DifferentiableAt ℂ (innerCompSeq g m) 0 :=
    (isInnerFunction_innerCompSeq hg m).differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)
  rw [← innerCompBlock_comp_innerCompSeq g hmn, deriv_comp 0 hd1 hd2, innerCompSeq_apply_zero hg0 m]

end InnerCompositions

/-! ### Equidistribution on the Unit Circle and Weyl's Criterion -/

section CircleEquidistribution

/-- A sequence `{z_n}_{n ≥ 1}` on `Complex.unitCircleSet` is equidistributed on the unit circle if
its normalized argument sequence `n ↦ (z n).arg / (2 * π)` is equidistributed modulo one. -/
def IsEquidistributedOnCircle (z : ℕ → ℂ) : Prop :=
  Real.IsEquidistributedModOne fun n : ℕ ↦ (z n).arg / (2 * Real.pi)

theorem isEquidistributedOnCircle_def (z : ℕ → ℂ) :
    IsEquidistributedOnCircle z =
      Real.IsEquidistributedModOne (fun n : ℕ ↦ (z n).arg / (2 * Real.pi)) := rfl

private lemma stdExp_arg_div_two_pi_eq {w : ℂ} (hw : ‖w‖ = 1) :
    CircleMethod.stdExp (w.arg / (2 * Real.pi)) = w := by
  rw [CircleMethod.stdExp_def]
  have harg : (2 * Real.pi * Complex.I * ((w.arg / (2 * Real.pi) : ℝ) : ℂ)) =
      (w.arg : ℂ) * Complex.I := by
    push_cast
    field_simp [Real.two_pi_pos.ne']
  rw [harg]
  simpa [hw] using Complex.norm_mul_exp_arg_mul_I w

/-- **Weyl's Criterion on the unit circle**: a sequence `{z_n}_{n ≥ 1}` with `‖z_n‖ = 1` is
equidistributed on `∂𝔻` if and only if `N⁻¹ ∑_{n=1}^N z_n^ℓ → 0` as `N → ∞` for every integer
`ℓ ≥ 1`. -/
theorem isEquidistributedOnCircle_iff_tendsto_pow_avg {z : ℕ → ℂ}
    (hz : ∀ n, 1 ≤ n → ‖z n‖ = 1) :
    IsEquidistributedOnCircle z ↔
      ∀ ℓ : ℕ, 1 ≤ ℓ →
        Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (z n) ^ ℓ) atTop (𝓝 0) := by
  rw [isEquidistributedOnCircle_def, Real.isEquidistributedModOne_iff_tendsto_stdExp]
  refine forall₂_congr fun ℓ _ ↦ ?_
  have hcongr : (fun N : ℕ ↦
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp ((ℓ : ℝ) * ((z n).arg / (2 * Real.pi)))) =
      fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (z n) ^ ℓ := by
    ext N
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [CircleMethod.stdExp_nat_mul, stdExp_arg_div_two_pi_eq (hz n (Finset.mem_Icc.mp hn).1)]
  rw [hcongr]

end CircleEquidistribution

end Papers.arxiv_2405_06411
