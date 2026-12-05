module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Théra, Jen-Chih Yao,
   "Perturbation Analysis of Error Bounds for Convex Functions on Banach Spaces",
   arXiv:2410.03687 (v1), https://arxiv.org/abs/2410.03687. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_03687/README.md.
-/

public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import Papers.arxiv_2410_03687.Defs

/-!
# Semi-Infinite Linear Systems, Active Sets, and Boundary Characterization

Foundational definitions, Lipschitz/convexity/Danskin directional-derivative calculus, and the
boundary characterization `\label{3.31}` for semi-infinite linear inequality systems
`⟨a*(t), x⟩ ≤ b(t)` (`t ∈ T`) on normed spaces (`arXiv:2410.03687v1`, Section 4), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03687.semiInfKernel`, `Papers.arxiv_2410_03687.semiInfFun`,
  `Papers.arxiv_2410_03687.semiInfEReal`, `Papers.arxiv_2410_03687.semiInfSolSet`,
  `Papers.arxiv_2410_03687.semiInfActiveSet`, `Papers.arxiv_2410_03687.hoffmanConst`,
  `Papers.arxiv_2410_03687.perturbedDual`, `Papers.arxiv_2410_03687.perturbedRhs`,
  `Papers.arxiv_2410_03687.activeZeroFamily`, `Papers.arxiv_2410_03687.activeMinimax`,
  `Papers.arxiv_2410_03687.activeMinimaxEReal`: semi-infinite linear system primitives and
  Hoffman constant.
* `Papers.arxiv_2410_03687.erealDirDeriv_semiInfEReal`,
  `Papers.arxiv_2410_03687.minSphereDirDeriv_semiInfEReal`: Danskin directional-derivative
  and unit-sphere minimax identities.
* `Papers.arxiv_2410_03687.frontier_semiInfSolSet_subset_zeroSet`,
  `Papers.arxiv_2410_03687.frontier_semiInfSolSet_eq_zeroSet_of_active_ne_zero`,
  `Papers.arxiv_2410_03687.frontier_semiInfSolSet_eq_zeroSet_of_minimax_pos`,
  `Papers.arxiv_2410_03687.counterexample_eq_3_31`: boundary characterization `\label{3.31}`,
  sufficient non-degeneracy conditions, and real-line counterexample when `0 ∈ a*(J(x))`.

## Source correspondence

Read against `Perturbation_Version1-1.tex` (`arXiv:2410.03687v1`,
Section 4, lines 1118–1150, 1180–1183): setup (`\label{4-1a}`–`\label{4-3a}`), Danskin formula
(`[SIAM13, Theorem 4.2.3]`), and `\label{3.31}`.

## Formalization Notes

* `\label{3.31}` (line 1148) fails when `0 ∈ a*(J(x))` (`counterexample_eq_3_31`); equality
  holds whenever every zero-level active index set contains a nonzero functional (in particular,
  under `\label{3.32}` on nontrivial normed spaces).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03687

open Filter Set Topology Metric VariationalAnalysis
open scoped ENNReal NNReal

private lemma ereal_le_coe_of_forall_pos_le_add {a : EReal} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ (b : EReal) + (ε : EReal)) : a ≤ (b : EReal) := by
  cases a with
  | bot => exact bot_le
  | top =>
    have h1 := h 1 zero_lt_one
    rw [← EReal.coe_add, top_le_iff] at h1
    exact absurd h1 (EReal.coe_ne_top _)
  | coe r =>
    exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦
      EReal.coe_le_coe_iff.mp (by simpa using h ε hε)

/-! ### Semi-infinite linear systems, active sets, and Hoffman's constant -/

section SemiInfDefs
variable {T X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Affine constraint kernel `(t, x) ↦ ⟨a*(t), x⟩ - b(t)` of `\label{4-1a}`. -/
def semiInfKernel (aStar : T → StrongDual ℝ X) (b : T → ℝ) (t : T) (x : X) : ℝ := aStar t x - b t
theorem semiInfKernel_def (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    semiInfKernel aStar b = fun t x ↦ aStar t x - b t := by rfl
@[simp, grind =] theorem semiInfKernel_apply (aStar : T → StrongDual ℝ X) (b : T → ℝ) (t : T)
    (x : X) : semiInfKernel aStar b t x = aStar t x - b t := by rfl

/-- Supremum residual `f_{a*, b}(x) := sup_{t ∈ T} (⟨a*(t), x⟩ - b(t))` via `supEnvelope`. -/
def semiInfFun (aStar : T → StrongDual ℝ X) (b : T → ℝ) (x : X) : ℝ :=
  Optimization.supEnvelope Set.univ (semiInfKernel aStar b) x
theorem semiInfFun_def (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    semiInfFun aStar b = Optimization.supEnvelope Set.univ (semiInfKernel aStar b) := by rfl
theorem semiInfFun_apply (aStar : T → StrongDual ℝ X) (b : T → ℝ) (x : X) :
    semiInfFun aStar b x = sSup ((fun t : T ↦ aStar t x - b t) '' Set.univ) := by rfl

/-- Extended-real lift `(f_{a*, b}(x) : EReal)` of `semiInfFun`. -/
def semiInfEReal (aStar : T → StrongDual ℝ X) (b : T → ℝ) (x : X) : EReal :=
  (semiInfFun aStar b x : EReal)
theorem semiInfEReal_def (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    semiInfEReal aStar b = fun x ↦ (semiInfFun aStar b x : EReal) := by rfl
@[simp, grind =] theorem semiInfEReal_apply (aStar : T → StrongDual ℝ X) (b : T → ℝ) (x : X) :
    semiInfEReal aStar b x = (semiInfFun aStar b x : EReal) := by rfl

/-- Feasible solution set `S_{a*, b} := {x ∈ X | ∀ t ∈ T, ⟨a*(t), x⟩ ≤ b(t)}` of `\label{4-1a}`. -/
def semiInfSolSet (aStar : T → StrongDual ℝ X) (b : T → ℝ) : Set X :=
  {x : X | ∀ t : T, aStar t x ≤ b t}
theorem semiInfSolSet_def (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    semiInfSolSet aStar b = {x : X | ∀ t : T, aStar t x ≤ b t} := by rfl
@[simp, grind =] theorem mem_semiInfSolSet_iff {aStar : T → StrongDual ℝ X} {b : T → ℝ} {x : X} :
    x ∈ semiInfSolSet aStar b ↔ ∀ t : T, aStar t x ≤ b t := by rfl

/-- Closedness of the solution set `S_{a*, b}`. -/
theorem isClosed_semiInfSolSet (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    IsClosed (semiInfSolSet aStar b) :=
  (show semiInfSolSet aStar b = ⋂ t : T, {x : X | aStar t x ≤ b t} by ext x; simp) ▸
    isClosed_iInter fun t ↦ isClosed_le (aStar t).continuous continuous_const

/-- Convexity of the solution set `S_{a*, b}`. -/
theorem convex_semiInfSolSet (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    Convex ℝ (semiInfSolSet aStar b) := fun x hx y hy a c ha hc hac t ↦ by
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx t) ha)
    (mul_le_mul_of_nonneg_left (hy t) hc)).trans_eq (by linear_combination b t * hac)

/-- Active index set `J_{a*, b}(x) := {t ∈ T | ⟨a*(t), x⟩ - b(t) = f_{a*, b}(x)}`. -/
def semiInfActiveSet (aStar : T → StrongDual ℝ X) (b : T → ℝ) (x : X) : Set T :=
  Optimization.activeSupSet Set.univ (semiInfKernel aStar b) x
theorem semiInfActiveSet_def (aStar : T → StrongDual ℝ X) (b : T → ℝ) (x : X) :
    semiInfActiveSet aStar b x = Optimization.activeSupSet Set.univ (semiInfKernel aStar b) x := by
  rfl
@[simp, grind =] theorem mem_semiInfActiveSet_iff {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    {x : X} {t : T} : t ∈ semiInfActiveSet aStar b x ↔ aStar t x - b t = semiInfFun aStar b x := by
  simp [semiInfActiveSet_def, semiInfFun_def]

/-- Hoffman's constant `σ(a*, b)` of `\label{4-1a}`, valued in `ℝ≥0∞`. -/
def hoffmanConst (aStar : T → StrongDual ℝ X) (b : T → ℝ) : ℝ≥0∞ :=
  sSup {ENNReal.ofReal σ | (σ : ℝ) (_ : 0 < σ) (_ : ∀ x : X,
    ENNReal.ofReal σ * Metric.infEDist x (semiInfSolSet aStar b) ≤
      posPart (semiInfEReal aStar b) x)}
theorem hoffmanConst_def (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    hoffmanConst aStar b = sSup {ENNReal.ofReal σ | (σ : ℝ) (_ : 0 < σ) (_ : ∀ x : X,
      ENNReal.ofReal σ * Metric.infEDist x (semiInfSolSet aStar b) ≤
        posPart (semiInfEReal aStar b) x)} := by rfl

/-- Rank-one perturbed dual functional family `ã*(t) := a*(t) + ε • u*`. -/
def perturbedDual (aStar : T → StrongDual ℝ X) (ε : ℝ) (uStar : StrongDual ℝ X) (t : T) :
    StrongDual ℝ X := aStar t + ε • uStar
theorem perturbedDual_def (aStar : T → StrongDual ℝ X) (ε : ℝ) (uStar : StrongDual ℝ X) :
    perturbedDual aStar ε uStar = fun t ↦ aStar t + ε • uStar := by rfl
@[simp, grind =] theorem perturbedDual_apply (aStar : T → StrongDual ℝ X) (ε : ℝ)
    (uStar : StrongDual ℝ X) (t : T) : perturbedDual aStar ε uStar t = aStar t + ε • uStar := by rfl

/-- Rank-one perturbed right-hand side `b̃(t) := b(t) + ε ⟨u*, x̃⟩`. -/
def perturbedRhs (b : T → ℝ) (ε : ℝ) (uStar : StrongDual ℝ X) (xTilde : X) (t : T) : ℝ :=
  b t + ε * uStar xTilde
theorem perturbedRhs_def (b : T → ℝ) (ε : ℝ) (uStar : StrongDual ℝ X) (xTilde : X) :
    perturbedRhs b ε uStar xTilde = fun t ↦ b t + ε * uStar xTilde := by rfl
@[simp, grind =] theorem perturbedRhs_apply (b : T → ℝ) (ε : ℝ) (uStar : StrongDual ℝ X)
    (xTilde : X) (t : T) : perturbedRhs b ε uStar xTilde t = b t + ε * uStar xTilde := by rfl

/-- Family `J := {J_{a*, b}(x) | f_{a*, b}(x) = 0}` (`Perturbation_Version1-1.tex` line 1161). -/
def activeZeroFamily (aStar : T → StrongDual ℝ X) (b : T → ℝ) : Set (Set T) :=
  {semiInfActiveSet aStar b x | (x : X) (_ : semiInfFun aStar b x = 0)}
theorem activeZeroFamily_def (aStar : T → StrongDual ℝ X) (b : T → ℝ) :
    activeZeroFamily aStar b =
      {semiInfActiveSet aStar b x | (x : X) (_ : semiInfFun aStar b x = 0)} := by rfl
@[simp, grind =] theorem mem_activeZeroFamily_iff {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    {J : Set T} : J ∈ activeZeroFamily aStar b ↔
      ∃ x : X, semiInfFun aStar b x = 0 ∧ semiInfActiveSet aStar b x = J := by
  simp [activeZeroFamily_def]

/-- Extended-real unit-sphere minimax value `⨅_{‖h‖ = 1} ⨆_{t ∈ J} ⟨a*(t), h⟩`. -/
def activeMinimaxEReal (aStar : T → StrongDual ℝ X) (J : Set T) : EReal :=
  ⨅ h : Metric.sphere (0 : X) 1, ⨆ t : J, (aStar t.1 h.1 : EReal)
theorem activeMinimaxEReal_def (aStar : T → StrongDual ℝ X) (J : Set T) :
    activeMinimaxEReal aStar J =
      ⨅ h : Metric.sphere (0 : X) 1, ⨆ t : J, (aStar t.1 h.1 : EReal) := by rfl

/-- Real unit-sphere minimax value `inf_{‖h‖ = 1} sup_{t ∈ J} ⟨a*(t), h⟩`. -/
def activeMinimax (aStar : T → StrongDual ℝ X) (J : Set T) : ℝ :=
  sInf ((fun h : X ↦ sSup ((fun t : T ↦ aStar t h) '' J)) '' Metric.sphere (0 : X) 1)
theorem activeMinimax_def (aStar : T → StrongDual ℝ X) (J : Set T) :
    activeMinimax aStar J =
      sInf ((fun h : X ↦ sSup ((fun t : T ↦ aStar t h) '' J)) '' Metric.sphere (0 : X) 1) := by rfl

end SemiInfDefs

/-! ### Compactness, Lipschitz continuity, convexity, and Danskin's directional derivative -/

section SemiInfKernelHelpers
variable {T X : Type*} [TopologicalSpace T] [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Continuity of the rank-one perturbed dual functional family `perturbedDual aStar ε uStar`. -/
theorem continuous_perturbedDual {aStar : T → StrongDual ℝ X} (ha : Continuous aStar)
    (ε : ℝ) (uStar : StrongDual ℝ X) : Continuous (perturbedDual aStar ε uStar) :=
  ha.add continuous_const

/-- Continuity of the rank-one perturbed right-hand side `perturbedRhs b ε uStar xTilde`. -/
theorem continuous_perturbedRhs {b : T → ℝ} (hb : Continuous b) (ε : ℝ)
    (uStar : StrongDual ℝ X) (xTilde : X) : Continuous (perturbedRhs b ε uStar xTilde) :=
  hb.add continuous_const

private lemma continuous_semiInfKernel_left {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) :
    Continuous (fun t : T ↦ semiInfKernel aStar b t x) :=
  ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp ha).sub hb

private lemma exists_norm_aStar_bound [CompactSpace T] {aStar : T → StrongDual ℝ X}
    (ha : Continuous aStar) : ∃ M : ℝ≥0, ∀ t : T, ‖aStar t‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image (continuous_norm.comp ha)).bddAbove
  exact ⟨⟨max C 0, le_max_right C 0⟩, fun t ↦ (hC ⟨t, mem_univ t, rfl⟩).trans (le_max_left C 0)⟩

/-- Compactness of `J_{a*, b}(x)` (`Perturbation_Version1-1.tex` line 1129). -/
theorem isCompact_semiInfActiveSet [CompactSpace T] {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) : IsCompact (semiInfActiveSet aStar b x) :=
  Optimization.isCompact_activeSupSet isCompact_univ
    (continuous_semiInfKernel_left ha hb x).continuousOn

/-- Pointwise upper bound `⟨a*(t), x⟩ - b(t) ≤ f_{a*, b}(x)` on compact `T`. -/
theorem le_semiInfFun [CompactSpace T] {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) (t : T) :
    aStar t x - b t ≤ semiInfFun aStar b x :=
  Optimization.le_supEnvelope isCompact_univ
    (continuous_semiInfKernel_left ha hb x).continuousOn (mem_univ t)

/-- On a nontrivial normed space and nonempty compact `J ⊆ T`, `activeMinimaxEReal` equals the
coercion of the finite real minimax `activeMinimax`. -/
theorem activeMinimaxEReal_eq_coe [Nontrivial X] {aStar : T → StrongDual ℝ X} {J : Set T}
    (ha : ContinuousOn aStar J) (hJ_comp : IsCompact J) (hJ_ne : J.Nonempty) :
    activeMinimaxEReal aStar J = (activeMinimax aStar J : EReal) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hh₀ : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : X) 1 := by
    simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']
  obtain ⟨C, hC⟩ := (hJ_comp.image_of_continuousOn (continuous_norm.comp_continuousOn ha)).bddAbove
  have hsup_eq : ∀ h : Metric.sphere (0 : X) 1, (⨆ t : J, (aStar t.1 h.1 : EReal)) =
      ((sSup ((fun t : T ↦ aStar t h.1) '' J) : ℝ) : EReal) := fun h ↦ by
    have hc := (ContinuousLinearMap.apply ℝ ℝ h.1).continuous.comp_continuousOn ha
    obtain ⟨t_m, ht_m, hmax⟩ := hJ_comp.exists_isMaxOn hJ_ne hc
    have hreal : sSup ((fun t : T ↦ aStar t h.1) '' J) = aStar t_m h.1 := le_antisymm
      (csSup_le (hJ_ne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hmax hq))
      (le_csSup (hJ_comp.image_of_continuousOn hc).bddAbove ⟨t_m, ht_m, rfl⟩)
    exact hreal ▸ le_antisymm (iSup_le fun t ↦ EReal.coe_le_coe_iff.mpr (hmax t.2))
      (le_iSup (fun t : J ↦ (aStar t.1 h.1 : EReal)) ⟨t_m, ht_m⟩)
  have hbdd : BddBelow
      ((fun h : X ↦ sSup ((fun t : T ↦ aStar t h) '' J)) '' Metric.sphere (0 : X) 1) := by
    refine ⟨-max C 0, ?_⟩; rintro _ ⟨h, hh, rfl⟩; obtain ⟨t₀, ht₀⟩ := hJ_ne
    have hc := (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp_continuousOn ha
    have hop : |aStar t₀ h| ≤ ‖aStar t₀‖ := by
      simpa [Real.norm_eq_abs, show ‖h‖ = 1 by simpa using hh] using (aStar t₀).le_opNorm h
    have hCt₀ : ‖aStar t₀‖ ≤ max C 0 := (hC ⟨t₀, ht₀, rfl⟩).trans (le_max_left C 0)
    exact (by linarith [(abs_le.mp hop).1] : -max C 0 ≤ aStar t₀ h).trans
      (le_csSup (hJ_comp.image_of_continuousOn hc).bddAbove ⟨t₀, ht₀, rfl⟩)
  rw [activeMinimaxEReal_def, activeMinimax_def]; simp_rw [hsup_eq]
  refine le_antisymm (ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_iInf fun h ↦ EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨h.1, h.2, rfl⟩))
  have hne_sph :
      ((fun h : X ↦ sSup ((fun t : T ↦ aStar t h) '' J)) '' Metric.sphere (0 : X) 1).Nonempty :=
    ⟨_, ⟨_, hh₀, rfl⟩⟩
  obtain ⟨_, ⟨h₁, hh₁, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne_sph (lt_add_of_pos_right (sInf _) hε)
  exact (iInf_le _ ⟨h₁, hh₁⟩).trans (by rw [← EReal.coe_add, EReal.coe_le_coe_iff]; exact hlt.le)

/-- Absolute value of `activeMinimaxEReal` on a nontrivial normed space for nonempty compact
`J ⊆ T`. -/
theorem activeMinimaxEReal_abs_eq [Nontrivial X] {aStar : T → StrongDual ℝ X} {J : Set T}
    (ha : ContinuousOn aStar J) (hJ_comp : IsCompact J) (hJ_ne : J.Nonempty) :
    (activeMinimaxEReal aStar J).abs = ENNReal.ofReal |activeMinimax aStar J| := by
  rw [activeMinimaxEReal_eq_coe ha hJ_comp hJ_ne, EReal.abs_def]

end SemiInfKernelHelpers

section SemiInfCalculus
variable {T X : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Upper-bound characterization `f_{a*, b}(x) ≤ c ↔ ∀ t, ⟨a*(t), x⟩ - b(t) ≤ c`. -/
theorem semiInfFun_le_iff {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) {x : X} {c : ℝ} :
    semiInfFun aStar b x ≤ c ↔ ∀ t : T, aStar t x - b t ≤ c := by
  simpa [semiInfFun_def] using Optimization.supEnvelope_le_iff univ_nonempty isCompact_univ
    (continuous_semiInfKernel_left ha hb x).continuousOn (b := c)

/-- Nonemptiness of `J_{a*, b}(x)` on compact nonempty `T`. -/
theorem nonempty_semiInfActiveSet {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) : (semiInfActiveSet aStar b x).Nonempty :=
  Optimization.nonempty_activeSupSet univ_nonempty isCompact_univ
    (continuous_semiInfKernel_left ha hb x).continuousOn

/-- Equality `S_{a*, b} = S_{f_{a*, b}}` for continuous `(a*, b)` on compact nonempty `T`. -/
theorem semiInfSolSet_eq_sublevelZero {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    semiInfSolSet aStar b = sublevelZero (semiInfEReal aStar b) := by
  ext x; simp [semiInfFun_le_iff ha hb]

theorem mem_semiInfSolSet_iff_semiInfFun_le_zero {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) {x : X} :
    x ∈ semiInfSolSet aStar b ↔ semiInfFun aStar b x ≤ 0 := by
  rw [semiInfSolSet_eq_sublevelZero ha hb, mem_sublevelZero_iff, semiInfEReal_apply,
    EReal.coe_nonpos]

/-- Global Lipschitz continuity of `semiInfFun aStar b` on compact nonempty `T`. -/
theorem exists_lipschitzWith_semiInfFun {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    ∃ M : ℝ≥0, LipschitzWith M (semiInfFun aStar b) := by
  obtain ⟨M, hM⟩ := exists_norm_aStar_bound ha
  have hstep : ∀ u v : X, semiInfFun aStar b u - semiInfFun aStar b v ≤ (M : ℝ) * ‖u - v‖ := by
    intro u v; rw [sub_le_iff_le_add, semiInfFun_le_iff ha hb]; intro t
    have hbd : aStar t u - aStar t v ≤ (M : ℝ) * ‖u - v‖ :=
      ((map_sub _ _ _).symm.trans_le ((le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using (aStar t).le_opNorm (u - v)))).trans
        (mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _))
    linarith [le_semiInfFun ha hb v t]
  refine ⟨M, lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_⟩; rw [Real.norm_eq_abs, abs_le]
  exact ⟨by have := hstep y x; rw [norm_sub_rev] at this; linarith, hstep x y⟩

/-- Continuity of `semiInfFun aStar b` (`Perturbation_Version1-1.tex` line 1146). -/
theorem continuous_semiInfFun {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) : Continuous (semiInfFun aStar b) :=
  (exists_lipschitzWith_semiInfFun ha hb).choose_spec.continuous

/-- Convexity of `semiInfFun aStar b` on `X`. -/
theorem convexOn_semiInfFun {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) : ConvexOn ℝ Set.univ (semiInfFun aStar b) := by
  refine Optimization.convexOn_supEnvelope convex_univ univ_nonempty isCompact_univ
    (fun t _ ↦ ⟨convex_univ, fun x _ y _ a c _ _ hac ↦ ?_⟩)
    (fun x _ ↦ (continuous_semiInfKernel_left ha hb x).continuousOn)
  simp only [semiInfKernel_apply, map_add, map_smul, smul_eq_mul]
  exact le_of_eq (by linear_combination b t * hac)

/-- Membership `semiInfEReal aStar b ∈ Γ₀(X)` for continuous `(a*, b)` on compact nonempty `T`. -/
theorem inGamma0_semiInfEReal {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) : InGamma0 (semiInfEReal aStar b) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    (continuous_coe_real_ereal.comp (continuous_semiInfFun ha hb)).lowerSemicontinuous, ?_⟩
  intro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a c ha_nn hc_nn hac
  simp only [mem_ofPred_eq, semiInfEReal_apply, EReal.coe_le_coe_iff, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  exact ((convexOn_semiInfFun ha hb).2 trivial trivial ha_nn hc_nn hac).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ ha_nn) (mul_le_mul_of_nonneg_left h₂ hc_nn))

/-- Hoffman's constant `σ(a*, b)` agrees with `globalErrorModulus (semiInfEReal aStar b)`. -/
theorem hoffmanConst_eq_globalErrorModulus {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    hoffmanConst aStar b = globalErrorModulus (semiInfEReal aStar b) := by
  have hsol := semiInfSolSet_eq_sublevelZero ha hb; rw [hoffmanConst_def]; simp_rw [hsol]
  set S := sublevelZero (semiInfEReal aStar b); set f := semiInfEReal aStar b
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨σ, hσ_pos, hbound, rfl⟩
    have hne : S.Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty; have hb0 := hbound 0
      rw [hempty, Metric.infEDist_empty, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hσ_pos).ne',
        top_le_iff, posPart_apply, EReal.toENNReal_eq_top_iff] at hb0
      exact EReal.coe_ne_top _ hb0
    rw [globalErrorModulus_eq_biInf]; refine le_iInf₂ fun x hx ↦ ?_
    by_cases hdz : Metric.infEDist x S = 0
    · rw [hdz, div_eq_mul_inv, ENNReal.inv_zero, ENNReal.mul_top (posPart_pos_iff.mpr hx).ne']
      exact le_top
    · exact (ENNReal.le_div_iff_mul_le (.inl hdz) (.inl (Metric.infEDist_ne_top hne))).mpr
        (hbound x)
  · by_contra! hlt; obtain ⟨d, hd_gt, hd_lt⟩ := exists_between hlt
    have hd_pos : 0 < d := lt_of_le_of_lt bot_le hd_gt
    have hd_top : d ≠ ⊤ := ne_top_of_lt hd_lt
    have hσ_eq : ENNReal.ofReal d.toReal = d := ENNReal.ofReal_toReal hd_top
    refine not_le_of_gt hd_gt (le_sSup ⟨d.toReal, ENNReal.toReal_pos hd_pos.ne' hd_top,
      fun x ↦ ?_, hσ_eq⟩)
    rw [hσ_eq]; by_cases hx : x ∈ S
    · rw [Metric.infEDist_zero_of_mem hx, mul_zero]; exact bot_le
    · have hle : d ≤ posPart f x / Metric.infEDist x S := hd_lt.le.trans
        (by rw [globalErrorModulus_eq_biInf]; exact iInf₂_le x (notMem_sublevelZero_iff.mp hx))
      by_cases hdt : Metric.infEDist x S = ⊤
      · rw [hdt, ENNReal.div_top] at hle; exact absurd (lt_of_lt_of_le hd_pos hle) (lt_irrefl 0)
      · by_cases hdz : Metric.infEDist x S = 0
        · rw [hdz, mul_zero]; exact bot_le
        · exact (ENNReal.le_div_iff_mul_le (.inl hdz) (.inl hdt)).mp hle

/-- Positivity of Hoffman's constant `σ(a*, b)` characterizes the global error bound property
(`\label{4-2a}`, `Perturbation_Version1-1.tex` lines 1131–1138). -/
theorem hasGlobalErrorBound_semiInfEReal_iff_pos_hoffmanConst {aStar : T → StrongDual ℝ X}
    {b : T → ℝ} (ha : Continuous aStar) (hb : Continuous b) :
    HasGlobalErrorBound (semiInfEReal aStar b) ↔ 0 < hoffmanConst aStar b := by
  rw [hoffmanConst_eq_globalErrorModulus ha hb]
  exact hasGlobalErrorBound_iff_pos_globalErrorModulus ⟨0, EReal.coe_ne_top _⟩

/-- Infimum characterization `σ(a*, b) = ⨅_{x ∉ S_{a*, b}} f_{a*, b}(x) / d(x, S_{a*, b})`
(`Perturbation_Version1-1.tex` line 1141). -/
theorem hoffmanConst_eq_biInf {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    hoffmanConst aStar b =
      ⨅ (x : X) (_ : x ∉ semiInfSolSet aStar b),
        ENNReal.ofReal (semiInfFun aStar b x) / Metric.infEDist x (semiInfSolSet aStar b) := by
  rw [hoffmanConst_eq_globalErrorModulus ha hb, globalErrorModulus_eq_biInf]
  simp_rw [semiInfSolSet_eq_sublevelZero ha hb, notMem_sublevelZero_iff]
  refine iInf_congr fun x ↦ iInf_congr fun _ ↦ ?_
  rw [posPart_eq_ofReal_toReal (f := semiInfEReal aStar b) (EReal.coe_ne_top _),
    semiInfEReal_apply, EReal.toReal_coe]

/-- Perturbation shift identity `f_{ã*, b̃}(x) = f_{a*, b}(x) + ε ⟨u*, x - x̃⟩` for
`\label{4-7a}`. -/
theorem semiInfFun_perturbed {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (ε : ℝ) (uStar : StrongDual ℝ X) (xTilde x : X) :
    semiInfFun (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar xTilde) x =
      semiInfFun aStar b x + ε * uStar (x - xTilde) := by
  have ha' := continuous_perturbedDual ha ε uStar
  have hb' := continuous_perturbedRhs hb ε uStar xTilde
  have hker : ∀ t : T, perturbedDual aStar ε uStar t x - perturbedRhs b ε uStar xTilde t =
      (aStar t x - b t) + ε * uStar (x - xTilde) := fun t ↦ by
    simp only [perturbedDual_apply, perturbedRhs_apply, add_apply, smul_apply, smul_eq_mul, map_sub]
    ring
  refine le_antisymm ((semiInfFun_le_iff ha' hb').mpr fun t ↦
    (hker t).trans_le (add_le_add_left (le_semiInfFun ha hb x t) _)) ?_
  obtain ⟨t₀, ht₀⟩ := nonempty_semiInfActiveSet ha hb x
  have hle := le_semiInfFun ha' hb' x t₀; rwa [hker t₀, mem_semiInfActiveSet_iff.mp ht₀] at hle

/-- Extended-real identity connecting `\label{4-7a}` to `linearPerturb`. -/
theorem semiInfEReal_perturbed_eq_linearPerturb {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (ε : ℝ) (uStar : StrongDual ℝ X) (xTilde : X) :
    semiInfEReal (perturbedDual aStar ε uStar) (perturbedRhs b ε uStar xTilde) =
      linearPerturb (semiInfEReal aStar b) xTilde ε uStar := by
  ext x; rw [semiInfEReal_apply, semiInfFun_perturbed ha hb, EReal.coe_add, linearPerturb_apply,
    semiInfEReal_apply]

/-- Upper semicontinuity of `x ↦ J_{a*, b}(x)` with respect to open neighborhoods `U` of
`J_{a*, b}(x)`. -/
theorem eventually_semiInfActiveSet_subset_of_isOpen {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) {U : Set T} (hU : IsOpen U)
    (hJU : semiInfActiveSet aStar b x ⊆ U) : ∀ᶠ y in 𝓝 x, semiInfActiveSet aStar b y ⊆ U := by
  by_cases hK : Uᶜ.Nonempty
  · set gapFn : T → ℝ := fun t ↦ semiInfFun aStar b x - (aStar t x - b t)
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hK
      (continuous_const.sub (continuous_semiInfKernel_left ha hb x)).continuousOn
    have hgap_pos : 0 < gapFn t₀ := sub_pos.mpr (lt_of_le_of_ne (le_semiInfFun ha hb x t₀)
      fun heq ↦ ht₀_mem (hJU (mem_semiInfActiveSet_iff.mpr heq)))
    obtain ⟨M, hM⟩ := exists_norm_aStar_bound ha
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hev₁ : ∀ᶠ y in 𝓝 x, |semiInfFun aStar b y - semiInfFun aStar b x| < gapFn t₀ / 2 := by
      filter_upwards [(continuous_semiInfFun ha hb).continuousAt.eventually
        (Metric.ball_mem_nhds _ (half_pos hgap_pos))] with y hy
      simpa [Real.dist_eq] using hy
    have hev₂ : ∀ᶠ y in 𝓝 x, ((M : ℝ) + 1) * ‖y - x‖ < gapFn t₀ / 2 := by
      filter_upwards [Metric.ball_mem_nhds x (div_pos (half_pos hgap_pos) hM1_pos)] with y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact mul_comm ((M : ℝ) + 1) ‖y - x‖ ▸ (lt_div_iff₀ hM1_pos).mp hy
    filter_upwards [hev₁, hev₂] with y hy₁ hy₂ t ht_act; by_contra ht_notU
    have hdiff : aStar t y - aStar t x ≤ ((M : ℝ) + 1) * ‖y - x‖ :=
      ((map_sub _ _ _).symm.trans_le ((le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using (aStar t).le_opNorm (y - x)))).trans
        (mul_le_mul_of_nonneg_right ((hM t).trans (by linarith)) (norm_nonneg _))
    have ht_gap : gapFn t₀ ≤ gapFn t := ht₀_min ht_notU
    have hact_eq := mem_semiInfActiveSet_iff.mp ht_act
    dsimp only [gapFn] at ht_gap; linarith [(abs_lt.mp hy₁).1]
  · rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hK
    exact Eventually.of_forall fun y ↦ hK ▸ subset_univ _

/-- Danskin's directional derivative formula for `semiInfEReal aStar b`:
`d^+ f_{a*, b}(x, h) = sup_{t ∈ J_{a*, b}(x)} ⟨a*(t), h⟩` (`[SIAM13, Theorem 4.2.3]`,
`Perturbation_Version1-1.tex` line 1182). -/
theorem erealDirDeriv_semiInfEReal {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x h : X) :
    erealDirDeriv (semiInfEReal aStar b) x h =
      ⨆ t : semiInfActiveSet aStar b x, (aStar t.1 h : EReal) := by
  have hlin_cont : Continuous (fun t : T ↦ aStar t h) :=
    (ContinuousLinearMap.apply ℝ ℝ h).continuous.comp ha
  obtain ⟨t_max, ht_max_mem, ht_max⟩ := (isCompact_semiInfActiveSet ha hb x).exists_isMaxOn
    (nonempty_semiInfActiveSet ha hb x) hlin_cont.continuousOn
  have hiSup_eq : (⨆ t : semiInfActiveSet aStar b x, (aStar t.1 h : EReal)) =
      (aStar t_max h : EReal) :=
    le_antisymm (iSup_le fun t ↦ EReal.coe_le_coe_iff.mpr (ht_max t.2))
      (le_iSup (fun t : semiInfActiveSet aStar b x ↦ (aStar t.1 h : EReal)) ⟨t_max, ht_max_mem⟩)
  rw [hiSup_eq]; refine le_antisymm (ereal_le_coe_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · have hlim : Tendsto (fun s : ℝ ↦ x + s • h) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have hc : Continuous (fun s : ℝ ↦ x + s • h) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact Tendsto.mono_left (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto) inf_le_left
    obtain ⟨s, hs_pos, hsU⟩ := (eventually_mem_nhdsWithin.and (hlim.eventually
      (eventually_semiInfActiveSet_subset_of_isOpen ha hb x (isOpen_lt hlin_cont continuous_const)
        fun t ht ↦ lt_of_le_of_lt (ht_max ht) (lt_add_of_pos_right _ hε)))).exists
    obtain ⟨t_s, ht_s⟩ := nonempty_semiInfActiveSet ha hb (x + s • h)
    have hnum : semiInfFun aStar b (x + s • h) - semiInfFun aStar b x ≤ s * aStar t_s h := by
      have hlin : aStar t_s (x + s • h) = aStar t_s x + s * aStar t_s h := by
        rw [map_add, map_smul, smul_eq_mul]
      linarith [mem_semiInfActiveSet_iff.mp ht_s, le_semiInfFun ha hb x t_s]
    refine (erealDirDeriv_le_secant _ x h hs_pos).trans ?_
    simp only [semiInfEReal_apply, ← EReal.coe_sub, ← EReal.coe_div, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact (div_le_div_of_nonneg_right hnum hs_pos.le).trans
      (by rw [mul_div_cancel_left₀ _ hs_pos.ne']; exact (hsU ht_s).le)
  · rw [erealDirDeriv_def]; refine le_iInf fun ⟨s, hs⟩ ↦ ?_
    simp only [semiInfEReal_apply, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff]
    have hlin : aStar t_max (x + s • h) = aStar t_max x + s * aStar t_max h := by
      rw [map_add, map_smul, smul_eq_mul]
    have hdiff : s * aStar t_max h ≤ semiInfFun aStar b (x + s • h) - semiInfFun aStar b x := by
      linarith [mem_semiInfActiveSet_iff.mp ht_max_mem, le_semiInfFun ha hb (x + s • h) t_max]
    exact (mul_div_cancel_left₀ (aStar t_max h) hs.ne').symm.trans_le
      (div_le_div_of_nonneg_right hdiff hs.le)

/-- Unit-sphere directional derivative identity
`inf_{‖h‖ = 1} d^+ f_{a*, b}(x, h) = inf_{‖h‖ = 1} sup_{t ∈ J_{a*, b}(x)} ⟨a*(t), h⟩`
(`Perturbation_Version1-1.tex` line 1182). -/
theorem minSphereDirDeriv_semiInfEReal {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) (x : X) :
    minSphereDirDeriv (semiInfEReal aStar b) x =
      activeMinimaxEReal aStar (semiInfActiveSet aStar b x) := by
  rw [minSphereDirDeriv_def, activeMinimaxEReal_def]
  exact iInf_congr fun h ↦ erealDirDeriv_semiInfEReal ha hb x h.1

/-- Unconditional inclusion `bdry(S_{a*, b}) ⊆ f_{a*, b}⁻¹(0)` for continuous `(a*, b)` on
compact nonempty `T`. -/
theorem frontier_semiInfSolSet_subset_zeroSet {aStar : T → StrongDual ℝ X} {b : T → ℝ}
    (ha : Continuous aStar) (hb : Continuous b) :
    frontier (semiInfSolSet aStar b) ⊆ {x : X | semiInfFun aStar b x = 0} := fun x hx ↦ by
  have hle : semiInfFun aStar b x ≤ 0 := (mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb).mp
    ((isClosed_semiInfSolSet aStar b).closure_eq ▸ hx.1)
  have hcl : (semiInfSolSet aStar b)ᶜ ⊆ {y : X | 0 ≤ semiInfFun aStar b y} := fun y hy ↦ by
    rw [mem_compl_iff, mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb, not_le] at hy; exact hy.le
  rw [frontier_eq_closure_inter_closure] at hx
  exact le_antisymm hle
    ((isClosed_le continuous_const (continuous_semiInfFun ha hb)).closure_subset_iff.mpr hcl hx.2)

/-- Sufficient condition for `\label{3.31}`: `bdry(S_{a*, b}) = f_{a*, b}⁻¹(0)` holds whenever
every zero-level active index set contains a nonzero functional `a*(t) ≠ 0`. -/
theorem frontier_semiInfSolSet_eq_zeroSet_of_active_ne_zero
    {aStar : T → StrongDual ℝ X} {b : T → ℝ} (ha : Continuous aStar) (hb : Continuous b)
    (hact : ∀ x : X, semiInfFun aStar b x = 0 → ∃ t ∈ semiInfActiveSet aStar b x, aStar t ≠ 0) :
    frontier (semiInfSolSet aStar b) = {x : X | semiInfFun aStar b x = 0} := by
  refine Subset.antisymm (frontier_semiInfSolSet_subset_zeroSet ha hb) fun x hx ↦ ?_
  rw [(isClosed_semiInfSolSet aStar b).frontier_eq]
  refine ⟨(mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb).mpr (le_of_eq hx), fun hx_int ↦ ?_⟩
  obtain ⟨t₀, ht₀_act, ht₀_ne⟩ := hact x hx
  obtain ⟨v, hv_pos⟩ : ∃ v : X, 0 < aStar t₀ v := by
    by_contra! hno
    exact ht₀_ne (ContinuousLinearMap.ext fun v ↦ le_antisymm (hno v) (by simpa using hno (-v)))
  have hv_pos_norm : 0 < ‖v‖ := norm_pos_iff.mpr fun hv0 ↦ hv_pos.ne' (by simp [hv0])
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  set s : ℝ := (r / 2) / ‖v‖; have hs_pos : 0 < s := div_pos (half_pos hr_pos) hv_pos_norm
  have hmem_ball : x + s • v ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs_pos.le, div_mul_cancel₀ _ hv_pos_norm.ne']; exact half_lt_self hr_pos
  have hmem_S := (mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb).mp (hball hmem_ball)
  have hle := le_semiInfFun ha hb (x + s • v) t₀
  have hact_eq : aStar t₀ x - b t₀ = 0 := (mem_semiInfActiveSet_iff.mp ht₀_act).trans hx
  rw [map_add, map_smul, smul_eq_mul] at hle; nlinarith

/-- Condition `\label{3.32}` on a nontrivial normed space automatically implies `\label{3.31}`:
`bdry(S_{a*, b}) = f_{a*, b}⁻¹(0)`. -/
theorem frontier_semiInfSolSet_eq_zeroSet_of_minimax_pos [Nontrivial X]
    {aStar : T → StrongDual ℝ X} {b : T → ℝ} (ha : Continuous aStar) (hb : Continuous b)
    {τ : ℝ} (hτ : 0 < τ)
    (hmin : ENNReal.ofReal τ ≤ ⨅ J ∈ activeZeroFamily aStar b, (activeMinimaxEReal aStar J).abs) :
    frontier (semiInfSolSet aStar b) = {x : X | semiInfFun aStar b x = 0} := by
  refine frontier_semiInfSolSet_eq_zeroSet_of_active_ne_zero ha hb fun x hx ↦ ?_
  by_contra! hall_zero; have hle := hmin.trans (iInf₂_le _ ⟨x, hx, rfl⟩)
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have : Nonempty (Metric.sphere (0 : X) 1) :=
    ⟨⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']⟩⟩
  have : Nonempty (semiInfActiveSet aStar b x) := (nonempty_semiInfActiveSet ha hb x).to_subtype
  have hzero_val : activeMinimaxEReal aStar (semiInfActiveSet aStar b x) = 0 := by
    rw [activeMinimaxEReal_def]
    simp_rw [fun h : Metric.sphere (0 : X) 1 ↦ show (⨆ t : semiInfActiveSet aStar b x,
      (aStar t.1 h.1 : EReal)) = 0 from by
      simp_rw [fun t : semiInfActiveSet aStar b x ↦ show (aStar t.1 h.1 : EReal) = 0 by
        simp [hall_zero t.1 t.2]]; exact iSup_const]
    exact iInf_const
  rw [hzero_val, EReal.abs_zero] at hle; exact not_le_of_gt (ENNReal.ofReal_pos.mpr hτ) hle

end SemiInfCalculus

/-! ### Counterexample to unquantified boundary equality `\label{3.31}` -/

section CounterexampleEq331

/-- Counterexample to unquantified equation `\label{3.31}` (line 1148): on `X = ℝ` over
`T = [0, 1]` with `a*(t) = t • id` and `b(t) = 0` (`f_{a*, b}(x) = max(0, x)`),
`S_{a*, b} = (-∞, 0]` is nonempty and proper,
yet `bdry(S_{a*, b}) = {0} ≠ (-∞, 0] = f_{a*, b}⁻¹(0)`. -/
theorem counterexample_eq_3_31 :
    let aStar : Set.Icc (0 : ℝ) 1 → StrongDual ℝ ℝ := fun t ↦ t.1 • ContinuousLinearMap.id ℝ ℝ
    let b : Set.Icc (0 : ℝ) 1 → ℝ := fun _ ↦ 0
    Continuous aStar ∧ Continuous b ∧ (semiInfSolSet aStar b).Nonempty ∧
      semiInfSolSet aStar b ≠ Set.univ ∧ frontier (semiInfSolSet aStar b) = {(0 : ℝ)} ∧
      {x : ℝ | semiInfFun aStar b x = 0} = Iic (0 : ℝ) ∧
      frontier (semiInfSolSet aStar b) ≠ {x : ℝ | semiInfFun aStar b x = 0} := by
  intro aStar b
  have ha : Continuous aStar := continuous_subtype_val.smul continuous_const
  have hb : Continuous b := continuous_const
  have hf_eq : ∀ x : ℝ, semiInfFun aStar b x = max 0 x := fun x ↦ by
    refine le_antisymm ((semiInfFun_le_iff ha hb).mpr fun ⟨t, ht0, ht1⟩ ↦ ?_) (max_le ?_ ?_)
    · simp only [aStar, b, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, sub_zero]
      rcases le_or_gt x 0 with hx0 | hx_pos
      · exact (mul_nonpos_of_nonneg_of_nonpos ht0 hx0).trans (le_max_left 0 x)
      · exact (mul_le_of_le_one_left hx_pos.le ht1).trans (le_max_right 0 x)
    · simpa [aStar, b] using le_semiInfFun ha hb x ⟨0, left_mem_Icc.mpr zero_le_one⟩
    · simpa [aStar, b] using le_semiInfFun ha hb x ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hsol : semiInfSolSet aStar b = Iic (0 : ℝ) := by
    ext x; simp [mem_semiInfSolSet_iff_semiInfFun_le_zero ha hb, hf_eq x]
  have hzero : {x : ℝ | semiInfFun aStar b x = 0} = Iic (0 : ℝ) := by ext x; simp [hf_eq x]
  have hfront : frontier (semiInfSolSet aStar b) = {(0 : ℝ)} := by rw [hsol, frontier_Iic]
  refine ⟨ha, hb, hsol ▸ ⟨0, self_mem_Iic⟩, ?_, hfront, hzero, ?_⟩
  · rw [hsol]; intro hall; have h1 : (1 : ℝ) ∈ Iic (0 : ℝ) := hall ▸ mem_univ 1; norm_num at h1
  · rw [hfront, hzero]; intro heq
    have hm1 : (-1 : ℝ) ∈ ({(0 : ℝ)} : Set ℝ) := heq ▸ (by norm_num : (-1 : ℝ) ∈ Iic (0 : ℝ))
    norm_num at hm1

end CounterexampleEq331

end Papers.arxiv_2410_03687
