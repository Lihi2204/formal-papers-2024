module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bartman-Szwarc, Anna Ochal, Mircea
   Sofonea, Domingo A. Tarzia, "A new penalty method for elliptic quasivariational
   inequalities", arXiv:2409.16031v1, https://arxiv.org/abs/2409.16031v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.ClarkeCalculus
public import PaperLib.Analysis.Variational.PseudomonotoneInequality
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Abstract Variational and Penalty Framework (`arxiv-2409.16031`, Sections 1–3)

Core definitions, standing hypotheses, and weak-to-norm continuity of compact linear operators on
closed balls for Problems `\mathcal{P}`, `\mathcal{Q}`, `\mathcal{Q}_n` in
Bartman-Szwarc–Ochal–Sofonea–Tarzia (*A new penalty method for elliptic quasivariational
inequalities*, `arXiv:2409.16031`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16031

open Bornology Filter Function Metric Set Topology
open scoped NNReal Topology

section AbstractDefs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Constraint hypothesis `(K)` (`main.tex:291`): `K` is a nonempty closed convex subset of `X`. -/
def IsAdmissibleConstraint (K : Set X) : Prop :=
  K.Nonempty ∧ IsClosed K ∧ Convex ℝ K

theorem isAdmissibleConstraint_def (K : Set X) :
    IsAdmissibleConstraint K ↔ K.Nonempty ∧ IsClosed K ∧ Convex ℝ K := Iff.rfl

@[simp, grind =] theorem isAdmissibleConstraint_iff {K : Set X} :
    IsAdmissibleConstraint K ↔ K.Nonempty ∧ IsClosed K ∧ Convex ℝ K := Iff.rfl

/-- Operator hypothesis `(A)` (`main.tex:296-308`): `A : X → StrongDual ℝ X` is pseudomonotone
and `m_A`-strongly monotone with `0 < m_A`. -/
def IsAdmissibleOperator (mA : ℝ) (A : X → StrongDual ℝ X) : Prop :=
  Variational.IsPseudomonotoneDualOp A ∧ 0 < mA ∧ Variational.IsStronglyMonotoneDualOp mA A

theorem isAdmissibleOperator_def (mA : ℝ) (A : X → StrongDual ℝ X) :
    IsAdmissibleOperator mA A ↔
      Variational.IsPseudomonotoneDualOp A ∧ 0 < mA ∧
        Variational.IsStronglyMonotoneDualOp mA A := Iff.rfl

@[simp, grind =] theorem isAdmissibleOperator_iff {mA : ℝ} {A : X → StrongDual ℝ X} :
    IsAdmissibleOperator mA A ↔
      Variational.IsPseudomonotoneDualOp A ∧ 0 < mA ∧
        Variational.IsStronglyMonotoneDualOp mA A := Iff.rfl

/-- Functional hypothesis `(φ)` (`main.tex:311-312`): `φ : X → ℝ` is convex and lower
semicontinuous on `X`. -/
def IsConvexLsc (φ : X → ℝ) : Prop :=
  ConvexOn ℝ Set.univ φ ∧ LowerSemicontinuous φ

theorem isConvexLsc_def (φ : X → ℝ) :
    IsConvexLsc φ ↔ ConvexOn ℝ Set.univ φ ∧ LowerSemicontinuous φ := Iff.rfl

@[simp, grind =] theorem isConvexLsc_iff {φ : X → ℝ} :
    IsConvexLsc φ ↔ ConvexOn ℝ Set.univ φ ∧ LowerSemicontinuous φ := Iff.rfl

/-- Problem `\mathcal{P}` (`\label{1}`, `main.tex:250-252`): find `u ∈ K` such that
`⟨Au, v - u⟩ + φ(v) - φ(u) ≥ ⟨f, v - u⟩` for all `v ∈ K`. -/
def IsSolP (K : Set X) (A : X → StrongDual ℝ X) (φ : X → ℝ) (f : StrongDual ℝ X) (u : X) :
    Prop :=
  u ∈ K ∧ ∀ v ∈ K, f (v - u) ≤ (A u) (v - u) + φ v - φ u

theorem isSolP_def (K : Set X) (A : X → StrongDual ℝ X) (φ : X → ℝ) (f : StrongDual ℝ X)
    (u : X) :
    IsSolP K A φ f u ↔ u ∈ K ∧ ∀ v ∈ K, f (v - u) ≤ (A u) (v - u) + φ v - φ u := Iff.rfl

@[simp, grind =] theorem isSolP_iff {K : Set X} {A : X → StrongDual ℝ X} {φ : X → ℝ}
    {f : StrongDual ℝ X} {u : X} :
    IsSolP K A φ f u ↔ u ∈ K ∧ ∀ v ∈ K, f (v - u) ≤ (A u) (v - u) + φ v - φ u := Iff.rfl

theorem isSolP_iff_isFirstKindVISol {K : Set X} {A : X → StrongDual ℝ X} {φ : X → ℝ}
    {f : StrongDual ℝ X} {u : X} :
    IsSolP K A φ f u ↔ Variational.IsFirstKindVISol K A φ f u := by
  rw [isSolP_iff, Variational.isFirstKindVISol_iff]

/-- Clarke regularity of `j : Y → ℝ` (`main.tex:350-356`): for all `u, v ∈ Y`, the right
directional derivative `lim_{t ↓ 0} (j(u + t • v) - j u) / t` exists and equals `j⁰(u; v)`. -/
def IsClarkeRegular (j : Y → ℝ) : Prop :=
  ∀ u v : Y,
    Tendsto (fun t : ℝ ↦ (j (u + t • v) - j u) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (TauCeti.clarkeDirDeriv j u v))

theorem isClarkeRegular_def (j : Y → ℝ) :
    IsClarkeRegular j ↔
      ∀ u v : Y,
        Tendsto (fun t : ℝ ↦ (j (u + t • v) - j u) / t) (𝓝[>] (0 : ℝ))
          (𝓝 (TauCeti.clarkeDirDeriv j u v)) := Iff.rfl

@[simp, grind =] theorem isClarkeRegular_iff {j : Y → ℝ} :
    IsClarkeRegular j ↔
      ∀ u v : Y,
        Tendsto (fun t : ℝ ↦ (j (u + t • v) - j u) / t) (𝓝[>] (0 : ℝ))
          (𝓝 (TauCeti.clarkeDirDeriv j u v)) := Iff.rfl

/-- Penalty potential hypothesis `(j)` (`main.tex:363-379`): `j` is locally Lipschitz, has linear
Clarke subdifferential growth `‖ξ‖ ≤ c₀ + c₁ ‖v‖`, and `j⁰(v; -v) ≤ d₁ (1 + ‖v‖)`. -/
def IsAdmissiblePenaltyPotential (c₀ c₁ d₁ : ℝ) (j : Y → ℝ) : Prop :=
  0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ d₁ ∧ LocallyLipschitz j ∧
    (∀ v : Y, ∀ ξ ∈ TauCeti.clarkeSubdiff j v, ‖ξ‖ ≤ c₀ + c₁ * ‖v‖) ∧
    ∀ v : Y, TauCeti.clarkeDirDeriv j v (-v) ≤ d₁ * (1 + ‖v‖)

theorem isAdmissiblePenaltyPotential_def (c₀ c₁ d₁ : ℝ) (j : Y → ℝ) :
    IsAdmissiblePenaltyPotential c₀ c₁ d₁ j ↔
      0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ d₁ ∧ LocallyLipschitz j ∧
        (∀ v : Y, ∀ ξ ∈ TauCeti.clarkeSubdiff j v, ‖ξ‖ ≤ c₀ + c₁ * ‖v‖) ∧
        ∀ v : Y, TauCeti.clarkeDirDeriv j v (-v) ≤ d₁ * (1 + ‖v‖) := Iff.rfl

@[simp, grind =] theorem isAdmissiblePenaltyPotential_iff {c₀ c₁ d₁ : ℝ} {j : Y → ℝ} :
    IsAdmissiblePenaltyPotential c₀ c₁ d₁ j ↔
      0 ≤ c₀ ∧ 0 ≤ c₁ ∧ 0 ≤ d₁ ∧ LocallyLipschitz j ∧
        (∀ v : Y, ∀ ξ ∈ TauCeti.clarkeSubdiff j v, ‖ξ‖ ≤ c₀ + c₁ * ‖v‖) ∧
        ∀ v : Y, TauCeti.clarkeDirDeriv j v (-v) ≤ d₁ * (1 + ‖v‖) := Iff.rfl

/-- Problem `\mathcal{Q}` (`\label{2}`, `main.tex:337-339`): find `u ∈ X` such that
`⟨Au, v - u⟩ + φ(v) - φ(u) + λ⁻¹ j⁰(γ u; γ v - γ u) ≥ ⟨f, v - u⟩` for all `v ∈ X`. -/
def IsSolQ (A : X → StrongDual ℝ X) (φ : X → ℝ) (j : Y → ℝ) (γ : X →L[ℝ] Y)
    (lam : ℝ) (f : StrongDual ℝ X) (u : X) : Prop :=
  ∀ v : X,
    f (v - u) ≤
      (A u) (v - u) + φ v - φ u + lam⁻¹ * TauCeti.clarkeDirDeriv j (γ u) (γ v - γ u)

theorem isSolQ_def (A : X → StrongDual ℝ X) (φ : X → ℝ) (j : Y → ℝ) (γ : X →L[ℝ] Y)
    (lam : ℝ) (f : StrongDual ℝ X) (u : X) :
    IsSolQ A φ j γ lam f u ↔
      ∀ v : X,
        f (v - u) ≤
          (A u) (v - u) + φ v - φ u + lam⁻¹ * TauCeti.clarkeDirDeriv j (γ u) (γ v - γ u) :=
  Iff.rfl

@[simp, grind =] theorem isSolQ_iff {A : X → StrongDual ℝ X} {φ : X → ℝ} {j : Y → ℝ}
    {γ : X →L[ℝ] Y} {lam : ℝ} {f : StrongDual ℝ X} {u : X} :
    IsSolQ A φ j γ lam f u ↔
      ∀ v : X,
        f (v - u) ≤
          (A u) (v - u) + φ v - φ u + lam⁻¹ * TauCeti.clarkeDirDeriv j (γ u) (γ v - γ u) :=
  Iff.rfl

/-- Lipschitz continuity `(A1)` (`main.tex:515-518`): `0 < M_A` and
`‖Au - Av‖_{X^*} ≤ M_A ‖u - v‖_X`. -/
def IsLipschitzDualOp (MA : ℝ) (A : X → StrongDual ℝ X) : Prop :=
  0 < MA ∧ ∀ u v : X, ‖A u - A v‖ ≤ MA * ‖u - v‖

theorem isLipschitzDualOp_def (MA : ℝ) (A : X → StrongDual ℝ X) :
    IsLipschitzDualOp MA A ↔ 0 < MA ∧ ∀ u v : X, ‖A u - A v‖ ≤ MA * ‖u - v‖ := Iff.rfl

@[simp, grind =] theorem isLipschitzDualOp_iff {MA : ℝ} {A : X → StrongDual ℝ X} :
    IsLipschitzDualOp MA A ↔ 0 < MA ∧ ∀ u v : X, ‖A u - A v‖ ≤ MA * ‖u - v‖ := Iff.rfl

/-- Bounded-ball Lipschitz condition `(φ1)` (`main.tex:521-525`): on every ball `‖u‖ ≤ D`, `φ` is
`L_D`-Lipschitz for some `L_D > 0`. -/
def IsBoundedBallLipschitz (φ : X → ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ LD : ℝ, 0 < LD ∧
    ∀ u v : X, ‖u‖ ≤ D → ‖v‖ ≤ D → |φ u - φ v| ≤ LD * ‖u - v‖

omit [NormedSpace ℝ X] in
theorem isBoundedBallLipschitz_def (φ : X → ℝ) :
    IsBoundedBallLipschitz φ ↔
      ∀ D : ℝ, 0 < D → ∃ LD : ℝ, 0 < LD ∧
        ∀ u v : X, ‖u‖ ≤ D → ‖v‖ ≤ D → |φ u - φ v| ≤ LD * ‖u - v‖ := Iff.rfl

omit [NormedSpace ℝ X] in
@[simp, grind =] theorem isBoundedBallLipschitz_iff {φ : X → ℝ} :
    IsBoundedBallLipschitz φ ↔
      ∀ D : ℝ, 0 < D → ∃ LD : ℝ, 0 < LD ∧
        ∀ u v : X, ‖u‖ ≤ D → ‖v‖ ≤ D → |φ u - φ v| ≤ LD * ‖u - v‖ := Iff.rfl

/-- Approximate variational inequality condition `(c2)(b)` (`main.tex:546-548`) for a sequence
`u : ℕ → X` and error sequence `ε : ℕ → ℝ` with `0 ≤ ε_n → 0`. -/
def ApproxVICondition (K : Set X) (A : X → StrongDual ℝ X) (φ : X → ℝ) (f : StrongDual ℝ X)
    (u : ℕ → X) (ε : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ n : ℕ, ∀ v ∈ K, f (v - u n) ≤ (A (u n)) (v - u n) + φ v - φ (u n) + ε n * (1 + ‖v - u n‖)

theorem approxVICondition_def (K : Set X) (A : X → StrongDual ℝ X) (φ : X → ℝ)
    (f : StrongDual ℝ X) (u : ℕ → X) (ε : ℕ → ℝ) :
    ApproxVICondition K A φ f u ε ↔
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ n : ℕ, ∀ v ∈ K,
          f (v - u n) ≤ (A (u n)) (v - u n) + φ v - φ (u n) + ε n * (1 + ‖v - u n‖) :=
  Iff.rfl

@[simp, grind =] theorem approxVICondition_iff {K : Set X} {A : X → StrongDual ℝ X}
    {φ : X → ℝ} {f : StrongDual ℝ X} {u : ℕ → X} {ε : ℕ → ℝ} :
    ApproxVICondition K A φ f u ε ↔
      (∀ n, 0 ≤ ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ n : ℕ, ∀ v ∈ K,
          f (v - u n) ≤ (A (u n)) (v - u n) + φ v - φ (u n) + ε n * (1 + ‖v - u n‖) :=
  Iff.rfl

/-- Penalty compatibility conditions `(j1)` and `(j2)` (`main.tex:594-595`). -/
def IsPenaltyCompatK (K : Set X) (γ : X →L[ℝ] Y) (j : Y → ℝ) : Prop :=
  (∀ u : X, ∀ v ∈ K, TauCeti.clarkeDirDeriv j (γ u) (γ v - γ u) ≤ 0) ∧
    ∀ u : X, (∀ v ∈ K, 0 ≤ TauCeti.clarkeDirDeriv j (γ u) (γ v - γ u)) → u ∈ K

theorem isPenaltyCompatK_def (K : Set X) (γ : X →L[ℝ] Y) (j : Y → ℝ) :
    IsPenaltyCompatK K γ j ↔
      (∀ u : X, ∀ v ∈ K, TauCeti.clarkeDirDeriv j (γ u) (γ v - γ u) ≤ 0) ∧
        ∀ u : X, (∀ v ∈ K, 0 ≤ TauCeti.clarkeDirDeriv j (γ u) (γ v - γ u)) → u ∈ K :=
  Iff.rfl

@[simp, grind =] theorem isPenaltyCompatK_iff {K : Set X} {γ : X →L[ℝ] Y} {j : Y → ℝ} :
    IsPenaltyCompatK K γ j ↔
      (∀ u : X, ∀ v ∈ K, TauCeti.clarkeDirDeriv j (γ u) (γ v - γ u) ≤ 0) ∧
        ∀ u : X, (∀ v ∈ K, 0 ≤ TauCeti.clarkeDirDeriv j (γ u) (γ v - γ u)) → u ∈ K :=
  Iff.rfl

end AbstractDefs

section CompactOperatorWeakCont

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every compact linear operator `γ : X →L[ℝ] Y` restricts to a continuous map from any closed
ball `closedBall 0 R` in the weak topology `WeakSpace ℝ X` to the norm topology on `Y`. -/
theorem continuousOn_weakSpace_closedBall_of_isCompactOperator
    {γ : X →L[ℝ] Y} (hγ : IsCompactOperator γ) (R : ℝ) :
    ContinuousOn (fun w : WeakSpace ℝ X ↦ γ ((toWeakSpace ℝ X).symm w))
      (toWeakSpace ℝ X '' closedBall (0 : X) R) := by
  rintro _ ⟨u₀, hu₀, rfl⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, hKC⟩ := hγ.image_closedBall_subset_compact 1
  obtain ⟨M, hMK⟩ := hK.isBounded.subset_closedBall (0 : Y)
  set M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hK_norm : ∀ y : K, ‖(y : Y)‖ ≤ M' := fun y ↦ by
    have h1 := hMK y.2
    rw [mem_closedBall_zero_iff] at h1
    exact h1.trans (le_max_left M 0)
  let restrictDual (yStar : StrongDual ℝ Y) : BoundedContinuousFunction K ℝ :=
    { toFun := fun y ↦ yStar (y : Y)
      continuous_toFun := yStar.continuous.comp continuous_subtype_val
      map_bounded' := ⟨2 * (‖yStar‖ * M'), fun y₁ y₂ ↦ by
        rw [Real.dist_eq]
        calc |yStar (y₁ : Y) - yStar (y₂ : Y)|
            ≤ |yStar (y₁ : Y)| + |yStar (y₂ : Y)| := abs_sub _ _
          _ = ‖yStar (y₁ : Y)‖ + ‖yStar (y₂ : Y)‖ := by simp only [Real.norm_eq_abs]
          _ ≤ ‖yStar‖ * ‖(y₁ : Y)‖ + ‖yStar‖ * ‖(y₂ : Y)‖ :=
              add_le_add (yStar.le_opNorm _) (yStar.le_opNorm _)
          _ ≤ ‖yStar‖ * M' + ‖yStar‖ * M' :=
              add_le_add (mul_le_mul_of_nonneg_left (hK_norm y₁) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hK_norm y₂) (norm_nonneg _))
          _ = 2 * (‖yStar‖ * M') := by ring⟩ }
  let A : Set (BoundedContinuousFunction K ℝ) := restrictDual '' closedBall (0 : StrongDual ℝ Y) 1
  have h_in_s : ∀ f ∈ A, ∀ y : K, f y ∈ Icc (-M') M' := by
    rintro _ ⟨yStar, hyStar, rfl⟩ y
    rw [mem_closedBall_zero_iff] at hyStar
    have hle : |yStar (y : Y)| ≤ M' := by
      calc |yStar (y : Y)| = ‖yStar (y : Y)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖yStar‖ * ‖(y : Y)‖ := yStar.le_opNorm _
        _ ≤ 1 * M' := mul_le_mul hyStar (hK_norm y) (norm_nonneg _) zero_le_one
        _ = M' := one_mul M'
    exact abs_le.1 hle
  have h_equi : Equicontinuous ((↑) : A → K → ℝ) := by
    intro y₁
    rw [Metric.equicontinuousAt_iff]
    intro δ hδ
    refine ⟨δ, hδ, fun y₂ hy₁₂ f ↦ ?_⟩
    rcases f with ⟨_, yStar, hyStar, rfl⟩
    rw [mem_closedBall_zero_iff] at hyStar
    rw [Real.dist_eq]
    calc |yStar (y₁ : Y) - yStar (y₂ : Y)|
        = |yStar ((y₁ : Y) - (y₂ : Y))| := by rw [map_sub]
      _ = ‖yStar ((y₁ : Y) - (y₂ : Y))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖yStar‖ * ‖(y₁ : Y) - (y₂ : Y)‖ := yStar.le_opNorm _
      _ ≤ 1 * dist y₂ y₁ := mul_le_mul hyStar (by
          rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]) (norm_nonneg _) zero_le_one
      _ = dist y₂ y₁ := one_mul _
      _ < δ := hy₁₂
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h_tb : TotallyBounded A :=
    (BoundedContinuousFunction.arzela_ascoli (Icc (-M') M') isCompact_Icc A
      (fun f y hf ↦ h_in_s f hf y) h_equi).totallyBounded.subset subset_closure
  set R' : ℝ := 2 * max R 0 + 1
  have hR'_pos : 0 < R' := by positivity
  set δ : ℝ := ε / (2 * R')
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨F, hFA, hF_finite, hF_cover⟩ :=
    totallyBounded_iff_subset.1 h_tb _ (Metric.dist_mem_uniformity hδ_pos)
  choose dualOf hdualOf_norm hdualOf_eq using fun f (hf : f ∈ F) ↦ hFA hf
  let U : Set (WeakSpace ℝ X) :=
    ⋂ (f : F), {w : WeakSpace ℝ X |
      |(dualOf f.1 f.2).comp γ ((toWeakSpace ℝ X).symm w - u₀)| < ε / 2}
  have : Finite F := hF_finite.to_subtype
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun f ↦ ?_
    let ℓ : StrongDual ℝ X := (dualOf f.1 f.2).comp γ
    have hcont : Continuous (fun w : WeakSpace ℝ X ↦ ℓ ((toWeakSpace ℝ X).symm w - u₀)) := by
      have heval : Continuous (fun w : WeakSpace ℝ X ↦ ℓ ((toWeakSpace ℝ X).symm w)) :=
        WeakBilin.eval_continuous (topDualPairing ℝ X).flip ℓ
      have hsub : (fun w : WeakSpace ℝ X ↦ ℓ ((toWeakSpace ℝ X).symm w - u₀)) =
          fun w ↦ ℓ ((toWeakSpace ℝ X).symm w) - ℓ u₀ := funext fun _ ↦ map_sub ℓ _ _
      rw [hsub]
      exact heval.sub continuous_const
    exact isOpen_lt hcont.abs continuous_const
  have hw₀U : toWeakSpace ℝ X u₀ ∈ U := by
    rw [mem_iInter]
    intro f
    simp only [mem_ofPred_eq, LinearEquiv.symm_apply_apply, sub_self, map_zero, abs_zero]
    exact half_pos hε
  filter_upwards [inter_mem_nhdsWithin (toWeakSpace ℝ X '' closedBall (0 : X) R)
    (hU_open.mem_nhds hw₀U)] with w ⟨hw_mem, hwU⟩
  rcases hw_mem with ⟨u, hu, rfl⟩
  rw [dist_eq_norm]
  obtain ⟨yStar, hyStar_norm, hyStar_eq⟩ := exists_dual_vector'' (𝕜 := ℝ) (γ (u - u₀))
  have hyStar_mem : restrictDual yStar ∈ A :=
    ⟨yStar, mem_closedBall_zero_iff.2 hyStar_norm, rfl⟩
  have hcov := hF_cover hyStar_mem
  rw [mem_iUnion₂] at hcov
  obtain ⟨f, hfF, hdist⟩ := hcov
  change dist (restrictDual yStar) f < δ at hdist
  let x : X := R'⁻¹ • (u - u₀)
  have hx_ball : x ∈ closedBall (0 : X) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR'_pos.le)]
    have hu_norm : ‖u‖ ≤ max R 0 := (mem_closedBall_zero_iff.1 hu).trans (le_max_left R 0)
    have hu₀_norm : ‖u₀‖ ≤ max R 0 := (mem_closedBall_zero_iff.1 hu₀).trans (le_max_left R 0)
    have hsub_le : ‖u - u₀‖ ≤ R' :=
      (norm_sub_le u u₀).trans (by linarith)
    rw [inv_mul_le_iff₀ hR'_pos, mul_one]
    exact hsub_le
  have hγx_K : γ x ∈ K := hKC ⟨x, hx_ball, rfl⟩
  have hdiff_x : |yStar (γ x) - (dualOf f hfF) (γ x)| < δ := by
    have hle := BoundedContinuousFunction.dist_coe_le_dist ⟨γ x, hγx_K⟩ |>.trans_lt hdist
    rw [← hdualOf_eq f hfF] at hle
    simpa only [restrictDual, BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk,
      Real.dist_eq] using hle
  have hdiff_full : |yStar (γ (u - u₀)) - (dualOf f hfF) (γ (u - u₀))| < ε / 2 := by
    have hscale : u - u₀ = R' • x := by
      dsimp [x]
      rw [smul_smul, mul_inv_cancel₀ hR'_pos.ne', one_smul]
    rw [hscale, γ.map_smul, yStar.map_smul, (dualOf f hfF).map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_sub, abs_mul, abs_of_pos hR'_pos]
    calc R' * |yStar (γ x) - (dualOf f hfF) (γ x)|
        < R' * δ := mul_lt_mul_of_pos_left hdiff_x hR'_pos
      _ = ε / 2 := by dsimp [δ]; field_simp
  have hwU_f : |(dualOf f hfF) (γ (u - u₀))| < ε / 2 := by
    have h1 := mem_iInter.1 hwU ⟨f, hfF⟩
    simpa only [mem_ofPred_eq, LinearEquiv.symm_apply_apply, ContinuousLinearMap.comp_apply]
      using h1
  change ‖γ u - γ u₀‖ < ε
  have hyStar_eq' : yStar (γ (u - u₀)) = ‖γ (u - u₀)‖ := by simpa using hyStar_eq
  rw [← γ.map_sub, ← hyStar_eq']
  calc yStar (γ (u - u₀))
      ≤ |yStar (γ (u - u₀))| := le_abs_self _
    _ = |(yStar (γ (u - u₀)) - (dualOf f hfF) (γ (u - u₀))) + (dualOf f hfF) (γ (u - u₀))| := by
        ring_nf
    _ ≤ |yStar (γ (u - u₀)) - (dualOf f hfF) (γ (u - u₀))| + |(dualOf f hfF) (γ (u - u₀))| :=
        abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_full hwU_f
    _ = ε := add_halves ε

end CompactOperatorWeakCont

end Papers.arxiv_2409_16031
