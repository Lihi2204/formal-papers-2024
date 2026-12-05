module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Bonet, "Ces\`aro operators on the
   space of analytic functions with logarithmic growth", arXiv:2409.11371,
   https://arxiv.org/abs/2409.11371v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LocallyConvex.OpenMapping.Webbed
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2409_11371.DiscHolomorphic

import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.ContinuousMap.CompactConvergence

/-!
# Weighted Banach Spaces $H_v^\infty$ and $H_v^0$ on the Unit Disc

This module formalizes radial weights and the weighted Banach spaces $H_v^\infty$ and $H_v^0$
from Section 1 of José Bonet's *Cesàro operators on the space of analytic functions with
logarithmic growth* (`arXiv:2409.11371`) under standard Lean axioms.

## Main declarations

* `IsDiscWeight`, `radialWeight`, `weightedSupNorm`, `MemWeightedInfty`,
  `WeightedHolomorphicInfty`, `VanishesAtInftyOnDisc`, `MemWeightedZero`,
  `WeightedHolomorphicZero`, `weightedLinkingZeroCLM`, `weightedLinkingCLM`:
  radial weights on $\mathbb{D}$, weighted Banach spaces $H_v^\infty$ and $H_v^0$, Landau
  $O$/$o$ characterizations, equality of $H_v^0$ with the closure of the polynomials in
  $H_v^\infty$, and compact linking operators under $\lim_{r \to 1^-} w(r)/v(r) = 0$.

## Source correspondence

* `main.tex`, Section 1 (lines 205–215):
  radial weights $v$, weighted Banach spaces $H_v^\infty$ and $H_v^0$, polynomial density in
  $H_v^0$, and compact inclusions $H_v^\infty \hookrightarrow H_w^0 \hookrightarrow H_w^\infty$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_11371

open Bornology Filter Metric Set Topology TopologicalSpace
open scoped BigOperators ComplexOrder NNReal Uniformity

/-! ### Part 3: Weights on $\mathbb{D}$ and weighted Banach spaces $H_v^\infty$, $H_v^0$ -/

section WeightedBanachSpaces

/-- A radial weight on $\mathbb{D}$ is a continuous, strictly positive, nonincreasing function
$v : [0, 1) \to (0, \infty)$ satisfying $\lim_{r \to 1^-} v(r) = 0$. -/
class IsDiscWeight (v : ℝ → ℝ) : Prop where
  /-- Continuity on $[0, 1)$. -/
  continuousOn : ContinuousOn v (Ico 0 1)
  /-- Strict positivity on $[0, 1)$. -/
  pos : ∀ r ∈ Ico 0 1, 0 < v r
  /-- Nonincreasing monotonicity on $[0, 1)$. -/
  antitoneOn : AntitoneOn v (Ico 0 1)
  /-- Vanishing as $r \to 1^-$. -/
  tendsto_zero : Tendsto v (nhdsWithin 1 (Iio 1)) (nhds 0)

/-- Radial extension $z \mapsto v(\lVert z \rVert)$ of a weight $v$ to $\mathbb{C}$. -/
noncomputable def radialWeight (v : ℝ → ℝ) (z : ℂ) : ℝ := v ‖z‖

/-- Definitional unfolding of `radialWeight`. -/
theorem radialWeight_def (v : ℝ → ℝ) (z : ℂ) : radialWeight v z = v ‖z‖ := rfl

/-- Evaluation formula for `radialWeight`. -/
@[simp, grind =]
theorem radialWeight_apply (v : ℝ → ℝ) (z : ℂ) : radialWeight v z = v ‖z‖ := rfl

/-- `radialWeight v z` is strictly positive on $\mathbb{D}$. -/
theorem radialWeight_pos (v : ℝ → ℝ) [IsDiscWeight v] {z : ℂ} (hz : ‖z‖ < 1) :
    0 < radialWeight v z :=
  IsDiscWeight.pos ‖z‖ ⟨norm_nonneg z, hz⟩

/-- `radialWeight v z` is nonnegative on $\mathbb{D}$. -/
theorem radialWeight_nonneg (v : ℝ → ℝ) [IsDiscWeight v] {z : ℂ} (hz : ‖z‖ < 1) :
    0 ≤ radialWeight v z :=
  (radialWeight_pos v hz).le

/-- `radialWeight v` is continuous on the open unit disc $\mathbb{D}$. -/
theorem radialWeight_continuousOn (v : ℝ → ℝ) [IsDiscWeight v] :
    ContinuousOn (radialWeight v) (ball (0 : ℂ) 1) :=
  IsDiscWeight.continuousOn.comp continuous_norm.continuousOn fun _ hz ↦
    ⟨norm_nonneg _, mem_ball_zero_iff.mp hz⟩

/-- Weighted supremum norm $\lVert f \rVert_v = \sup_{z \in \mathbb{D}} v(z)\lvert f(z)\rvert$
for $f \in H(\mathbb{D})$. -/
noncomputable def weightedSupNorm (v : ℝ → ℝ) (f : HolomorphicOnDisc) : ℝ :=
  sSup ((fun z : unitDisc ↦ radialWeight v z.1 * ‖f.val z‖) '' univ)

/-- Definitional unfolding of `weightedSupNorm`. -/
theorem weightedSupNorm_def (v : ℝ → ℝ) (f : HolomorphicOnDisc) :
    weightedSupNorm v f = sSup ((fun z : unitDisc ↦ radialWeight v z.1 * ‖f.val z‖) '' univ) := rfl

/-- Membership predicate for $H_v^\infty$: boundedness of $z \mapsto v(z)\lvert f(z)\rvert$ on
$\mathbb{D}$. -/
def MemWeightedInfty (v : ℝ → ℝ) (f : HolomorphicOnDisc) : Prop :=
  BddAbove ((fun z : unitDisc ↦ radialWeight v z.1 * ‖f.val z‖) '' univ)

/-- Definitional unfolding of `MemWeightedInfty`. -/
theorem memWeightedInfty_def (v : ℝ → ℝ) (f : HolomorphicOnDisc) :
    MemWeightedInfty v f =
      BddAbove ((fun z : unitDisc ↦ radialWeight v z.1 * ‖f.val z‖) '' univ) := rfl

/-- Characterization of `MemWeightedInfty` by an explicit uniform constant on $\mathbb{D}$. -/
@[simp, grind =]
theorem memWeightedInfty_iff {v : ℝ → ℝ} {f : HolomorphicOnDisc} :
    MemWeightedInfty v f ↔ ∃ C : ℝ, ∀ z : ℂ, ‖z‖ < 1 → v ‖z‖ * ‖toFunC f z‖ ≤ C := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, fun z hz ↦ ?_⟩
    have hmem : v ‖z‖ * ‖toFunC f z‖ ∈
        (fun w : unitDisc ↦ radialWeight v w.1 * ‖f.val w‖) '' univ := by
      refine ⟨⟨z, mem_unitDisc_iff.mpr hz⟩, mem_univ _, ?_⟩
      dsimp only
      rw [radialWeight_apply, toFunC_apply_coe f ⟨z, mem_unitDisc_iff.mpr hz⟩]
    exact hC hmem
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨w, -, rfl⟩
    dsimp only
    rw [radialWeight_apply, ← toFunC_apply_coe f w]
    exact hC w.1 (mem_unitDisc_iff.mp w.2)

/-- For $f \in H_v^\infty$, `weightedSupNorm v f ≤ C` iff `v ‖z‖ * ‖toFunC f z‖ ≤ C` on
$\mathbb{D}$. -/
theorem weightedSupNorm_le_iff (v : ℝ → ℝ) {f : HolomorphicOnDisc} (hf : MemWeightedInfty v f)
    {C : ℝ} :
    weightedSupNorm v f ≤ C ↔ ∀ z : ℂ, ‖z‖ < 1 → v ‖z‖ * ‖toFunC f z‖ ≤ C := by
  have hne : ((fun z : unitDisc ↦ radialWeight v z.1 * ‖f.val z‖) '' univ).Nonempty :=
    ⟨_, ⟨⟨0, zero_mem_unitDisc⟩, mem_univ _, rfl⟩⟩
  rw [weightedSupNorm_def, csSup_le_iff hf hne]
  constructor
  · intro h z hz
    have hmem : v ‖z‖ * ‖toFunC f z‖ ∈
        (fun z : unitDisc ↦ radialWeight v z.1 * ‖f.val z‖) '' univ := by
      refine ⟨⟨z, mem_unitDisc_iff.mpr hz⟩, mem_univ _, ?_⟩
      dsimp only
      rw [radialWeight_apply, toFunC_apply_coe f ⟨z, mem_unitDisc_iff.mpr hz⟩]
    exact h _ hmem
  · rintro h _ ⟨w, -, rfl⟩
    dsimp only
    rw [radialWeight_apply, ← toFunC_apply_coe f w]
    exact h w.1 (mem_unitDisc_iff.mp w.2)

/-- Nonnegativity of `weightedSupNorm v f`. -/
theorem weightedSupNorm_nonneg (v : ℝ → ℝ) [IsDiscWeight v] (f : HolomorphicOnDisc) :
    0 ≤ weightedSupNorm v f := by
  by_cases hbdd : MemWeightedInfty v f
  · have hmem : radialWeight v (0 : ℂ) * ‖f.val ⟨0, zero_mem_unitDisc⟩‖ ∈
        (fun w : unitDisc ↦ radialWeight v w.1 * ‖f.val w‖) '' univ :=
      ⟨⟨0, zero_mem_unitDisc⟩, mem_univ _, rfl⟩
    exact (mul_nonneg (radialWeight_nonneg v (by simp)) (norm_nonneg _)).trans
      (le_csSup hbdd hmem)
  · rw [weightedSupNorm, Real.sSup_of_not_bddAbove hbdd]

/-- Complex submodule of $H(\mathbb{D})$ formed by functions in $H_v^\infty$. -/
noncomputable def weightedInftySubmodule (v : ℝ → ℝ) [IsDiscWeight v] :
    Submodule ℂ HolomorphicOnDisc where
  carrier := {f | MemWeightedInfty v f}
  zero_mem' := memWeightedInfty_iff.mpr ⟨0, fun z _ ↦ by simp⟩
  add_mem' {f g} hf hg := by
    obtain ⟨C₁, hC₁⟩ := memWeightedInfty_iff.mp hf
    obtain ⟨C₂, hC₂⟩ := memWeightedInfty_iff.mp hg
    refine memWeightedInfty_iff.mpr ⟨C₁ + C₂, fun z hz ↦ ?_⟩
    have hv : 0 ≤ v ‖z‖ := radialWeight_nonneg v hz
    calc v ‖z‖ * ‖toFunC (f + g) z‖ = v ‖z‖ * ‖toFunC f z + toFunC g z‖ := by rw [toFunC_add]
      _ ≤ v ‖z‖ * (‖toFunC f z‖ + ‖toFunC g z‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hv
      _ = v ‖z‖ * ‖toFunC f z‖ + v ‖z‖ * ‖toFunC g z‖ := mul_add _ _ _
      _ ≤ C₁ + C₂ := add_le_add (hC₁ z hz) (hC₂ z hz)
  smul_mem' c {f} hf := by
    obtain ⟨C, hC⟩ := memWeightedInfty_iff.mp hf
    refine memWeightedInfty_iff.mpr ⟨‖c‖ * C, fun z hz ↦ ?_⟩
    have hv : 0 ≤ v ‖z‖ := radialWeight_nonneg v hz
    calc v ‖z‖ * ‖toFunC (c • f) z‖ = ‖c‖ * (v ‖z‖ * ‖toFunC f z‖) := by
          rw [toFunC_smul, norm_mul]; ring
      _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg c)

/-- Membership in `weightedInftySubmodule v`. -/
@[simp, grind =]
theorem mem_weightedInftySubmodule_iff (v : ℝ → ℝ) [IsDiscWeight v] {f : HolomorphicOnDisc} :
    f ∈ weightedInftySubmodule v ↔ MemWeightedInfty v f := Iff.rfl

/-- The weighted Banach space $H_v^\infty$, wrapped to equip it with the weighted supremum norm
topology rather than the compact-open subspace topology of $H(\mathbb{D})$. -/
structure WeightedHolomorphicInfty (v : ℝ → ℝ) [IsDiscWeight v] where
  /-- Underlying element of `weightedInftySubmodule v`. -/
  toSubtype : ↥(weightedInftySubmodule v)

namespace WeightedHolomorphicInfty

variable {v : ℝ → ℝ} [IsDiscWeight v]

/-- Underlying function in $H(\mathbb{D})$ of an element of $H_v^\infty$. -/
def toHolomorphic (f : WeightedHolomorphicInfty v) : HolomorphicOnDisc := f.toSubtype.1

/-- Definitional unfolding of `toHolomorphic`. -/
theorem toHolomorphic_def (f : WeightedHolomorphicInfty v) :
    f.toHolomorphic = f.toSubtype.1 := rfl

/-- Extensionality for `WeightedHolomorphicInfty v`. -/
@[ext]
theorem ext {f g : WeightedHolomorphicInfty v} (h : f.toHolomorphic = g.toHolomorphic) : f = g := by
  cases f; cases g
  congr 1
  exact Subtype.ext h

lemma toSubtype_injective :
    Function.Injective (toSubtype : WeightedHolomorphicInfty v → ↥(weightedInftySubmodule v)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congr_arg mk h

/-- Zero element of $H_v^\infty$. -/
noncomputable instance instZero : Zero (WeightedHolomorphicInfty v) := ⟨⟨0⟩⟩
/-- Addition on $H_v^\infty$. -/
noncomputable instance instAdd : Add (WeightedHolomorphicInfty v) :=
  ⟨fun f g ↦ ⟨f.toSubtype + g.toSubtype⟩⟩
/-- Negation on $H_v^\infty$. -/
noncomputable instance instNeg : Neg (WeightedHolomorphicInfty v) := ⟨fun f ↦ ⟨-f.toSubtype⟩⟩
/-- Subtraction on $H_v^\infty$. -/
noncomputable instance instSub : Sub (WeightedHolomorphicInfty v) :=
  ⟨fun f g ↦ ⟨f.toSubtype - g.toSubtype⟩⟩
/-- Natural scalar multiplication on $H_v^\infty$. -/
noncomputable instance instSMulNat : SMul ℕ (WeightedHolomorphicInfty v) :=
  ⟨fun n f ↦ ⟨n • f.toSubtype⟩⟩
/-- Integer scalar multiplication on $H_v^\infty$. -/
noncomputable instance instSMulInt : SMul ℤ (WeightedHolomorphicInfty v) :=
  ⟨fun n f ↦ ⟨n • f.toSubtype⟩⟩
/-- Complex scalar multiplication on $H_v^\infty$. -/
noncomputable instance instSMulComplex : SMul ℂ (WeightedHolomorphicInfty v) :=
  ⟨fun c f ↦ ⟨c • f.toSubtype⟩⟩
/-- Real scalar multiplication on $H_v^\infty$. -/
noncomputable instance instSMulReal : SMul ℝ (WeightedHolomorphicInfty v) :=
  ⟨fun r f ↦ ⟨r • f.toSubtype⟩⟩

/-- Additive commutative group structure on $H_v^\infty$. -/
noncomputable instance instAddCommGroup : AddCommGroup (WeightedHolomorphicInfty v) :=
  toSubtype_injective.addCommGroup toSubtype rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Complex vector space structure on $H_v^\infty$. -/
noncomputable instance instModuleComplex : Module ℂ (WeightedHolomorphicInfty v) :=
  toSubtype_injective.module ℂ
    { toFun := toSubtype, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

/-- Real vector space structure on $H_v^\infty$. -/
noncomputable instance instModuleReal : Module ℝ (WeightedHolomorphicInfty v) :=
  toSubtype_injective.module ℝ
    { toFun := toSubtype, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

/-- Compatibility of real and complex scalar multiplication on $H_v^\infty$. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (WeightedHolomorphicInfty v) where
  smul_assoc r c f := by
    apply toSubtype_injective
    exact smul_assoc r c f.toSubtype

/-- Weighted supremum norm on $H_v^\infty$. -/
noncomputable instance instNorm : Norm (WeightedHolomorphicInfty v) where
  norm f := weightedSupNorm v f.toHolomorphic

/-- Definitional formula for the norm on $H_v^\infty$. -/
theorem norm_def (f : WeightedHolomorphicInfty v) :
    ‖f‖ = weightedSupNorm v f.toHolomorphic := rfl

@[simp, grind =]
theorem toHolomorphic_zero : (0 : WeightedHolomorphicInfty v).toHolomorphic = 0 := rfl

@[simp, grind =]
theorem toHolomorphic_add (f g : WeightedHolomorphicInfty v) :
    (f + g).toHolomorphic = f.toHolomorphic + g.toHolomorphic := rfl

@[simp, grind =]
theorem toHolomorphic_neg (f : WeightedHolomorphicInfty v) :
    (-f).toHolomorphic = -f.toHolomorphic := rfl

@[simp, grind =]
theorem toHolomorphic_sub (f g : WeightedHolomorphicInfty v) :
    (f - g).toHolomorphic = f.toHolomorphic - g.toHolomorphic := rfl

@[simp, grind =]
theorem toHolomorphic_smul (c : ℂ) (f : WeightedHolomorphicInfty v) :
    (c • f).toHolomorphic = c • f.toHolomorphic := rfl

/-- Norm characterization on $H_v^\infty$. -/
theorem norm_le_iff {f : WeightedHolomorphicInfty v} {C : ℝ} :
    ‖f‖ ≤ C ↔ ∀ z : ℂ, ‖z‖ < 1 → v ‖z‖ * ‖toFunC f.toHolomorphic z‖ ≤ C :=
  weightedSupNorm_le_iff v f.toSubtype.2

/-- Pointwise weighted estimate $v(\lVert z \rVert) \lvert f(z) \rvert \le \lVert f \rVert_v$ for
all $z \in \mathbb{D}$. -/
theorem radialWeight_mul_norm_le_norm (f : WeightedHolomorphicInfty v) {z : ℂ} (hz : ‖z‖ < 1) :
    v ‖z‖ * ‖toFunC f.toHolomorphic z‖ ≤ ‖f‖ :=
  norm_le_iff.mp le_rfl z hz

/-- `NormedSpace.Core` witness for the weighted supremum norm on $H_v^\infty$. -/
theorem normedSpaceCore : NormedSpace.Core ℂ (WeightedHolomorphicInfty v) where
  norm_nonneg f := weightedSupNorm_nonneg v f.toHolomorphic
  norm_eq_zero_iff f := by
    constructor
    · intro hf
      ext z hz
      have hmul : v ‖z‖ * ‖toFunC f.toHolomorphic z‖ ≤ 0 :=
        (radialWeight_mul_norm_le_norm f hz).trans hf.le
      have hv : 0 < v ‖z‖ := radialWeight_pos v hz
      have hzero : ‖toFunC f.toHolomorphic z‖ ≤ 0 :=
        nonpos_of_mul_nonpos_right hmul hv
      rw [toHolomorphic_zero, toFunC_zero]
      exact norm_le_zero_iff.mp hzero
    · rintro rfl
      rw [norm_def]
      exact le_antisymm ((weightedSupNorm_le_iff v (0 : WeightedHolomorphicInfty v).toSubtype.2).mpr
        fun z _ ↦ show v ‖z‖ * ‖toFunC (0 : HolomorphicOnDisc) z‖ ≤ 0 from by
          rw [toFunC_zero, norm_zero, mul_zero])
        (weightedSupNorm_nonneg v _)
  norm_smul c f := by
    apply le_antisymm
    · refine norm_le_iff.mpr fun z hz ↦ ?_
      rw [toHolomorphic_smul, toFunC_smul, norm_mul]
      calc v ‖z‖ * (‖c‖ * ‖toFunC f.toHolomorphic z‖)
          = ‖c‖ * (v ‖z‖ * ‖toFunC f.toHolomorphic z‖) := by ring
        _ ≤ ‖c‖ * ‖f‖ :=
            mul_le_mul_of_nonneg_left (radialWeight_mul_norm_le_norm f hz) (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc
        have hzero : (0 : ℂ) • f = 0 := zero_smul ℂ f
        rw [norm_zero, zero_mul, hzero, norm_def]
        exact weightedSupNorm_nonneg v _
      · have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
        have hinv : ‖f‖ ≤ ‖c‖⁻¹ * ‖c • f‖ := by
          refine norm_le_iff.mpr fun z hz ↦ ?_
          have h := radialWeight_mul_norm_le_norm (c • f) hz
          rw [toHolomorphic_smul, toFunC_smul, norm_mul] at h
          calc v ‖z‖ * ‖toFunC f.toHolomorphic z‖
              = ‖c‖⁻¹ * (v ‖z‖ * (‖c‖ * ‖toFunC f.toHolomorphic z‖)) := by
                field_simp [hcn.ne']
            _ ≤ ‖c‖⁻¹ * ‖c • f‖ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg c))
        calc ‖c‖ * ‖f‖ ≤ ‖c‖ * (‖c‖⁻¹ * ‖c • f‖) :=
              mul_le_mul_of_nonneg_left hinv (norm_nonneg c)
          _ = ‖c • f‖ := by field_simp [hcn.ne']
  norm_triangle f g := by
    refine norm_le_iff.mpr fun z hz ↦ ?_
    rw [toHolomorphic_add, toFunC_add]
    have hv : 0 ≤ v ‖z‖ := radialWeight_nonneg v hz
    calc v ‖z‖ * ‖toFunC f.toHolomorphic z + toFunC g.toHolomorphic z‖
        ≤ v ‖z‖ * (‖toFunC f.toHolomorphic z‖ + ‖toFunC g.toHolomorphic z‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hv
      _ = v ‖z‖ * ‖toFunC f.toHolomorphic z‖ + v ‖z‖ * ‖toFunC g.toHolomorphic z‖ :=
          mul_add _ _ _
      _ ≤ ‖f‖ + ‖g‖ :=
          add_le_add (radialWeight_mul_norm_le_norm f hz) (radialWeight_mul_norm_le_norm g hz)

/-- Normed additive commutative group structure on $H_v^\infty$. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedHolomorphicInfty v) :=
  NormedAddCommGroup.ofCore normedSpaceCore

/-- Complex normed space structure on $H_v^\infty$. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (WeightedHolomorphicInfty v) :=
  NormedSpace.ofCore normedSpaceCore

/-- Real normed space structure on $H_v^\infty$. -/
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (WeightedHolomorphicInfty v) :=
  NormedSpace.restrictScalars ℝ ℂ (WeightedHolomorphicInfty v)

/-- Uniform bound on compact subdiscs `closedBall 0 r` (`0 ≤ r < 1`) in terms of `‖f‖`. -/
theorem norm_toFunC_le_div_of_norm_le (f : WeightedHolomorphicInfty v) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖toFunC f.toHolomorphic z‖ ≤ ‖f‖ / v r := by
  have hz1 : ‖z‖ < 1 := hz.trans_lt hr1
  have hvr : 0 < v r := IsDiscWeight.pos r ⟨hr0, hr1⟩
  have hmono : v r ≤ v ‖z‖ := IsDiscWeight.antitoneOn ⟨norm_nonneg z, hz1⟩ ⟨hr0, hr1⟩ hz
  rw [le_div_iff₀ hvr, mul_comm]
  calc v r * ‖toFunC f.toHolomorphic z‖ ≤ v ‖z‖ * ‖toFunC f.toHolomorphic z‖ :=
        mul_le_mul_of_nonneg_right hmono (norm_nonneg _)
    _ ≤ ‖f‖ := radialWeight_mul_norm_le_norm f hz1

/-- $H_v^\infty$ is a Banach space (`CompleteSpace`). -/
instance instCompleteSpace : CompleteSpace (WeightedHolomorphicInfty v) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ z : ℂ, CauchySeq (fun n ↦ toFunC (u n).toHolomorphic z) := fun z ↦ by
    by_cases hz : ‖z‖ < 1
    · have hvz : 0 < radialWeight v z := radialWeight_pos v hz
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε * v ‖z‖) (mul_pos hε hvz)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist := radialWeight_mul_norm_le_norm (u m - u n) hz
      rw [toHolomorphic_sub, toFunC_sub] at hdist
      rw [dist_eq_norm]
      have hmn : ‖u m - u n‖ < ε * v ‖z‖ := by simpa [dist_eq_norm] using hN m hm n hn
      calc ‖toFunC (u m).toHolomorphic z - toFunC (u n).toHolomorphic z‖
          ≤ ‖u m - u n‖ / v ‖z‖ := (le_div_iff₀' hvz).mpr hdist
        _ < (ε * v ‖z‖) / v ‖z‖ := div_lt_div_of_pos_right hmn hvz
        _ = ε := mul_div_cancel_right₀ ε hvz.ne'
    · rw [Metric.cauchySeq_iff]
      intro ε hε
      refine ⟨0, fun m _ n _ ↦ ?_⟩
      have h1 : toFunC (u m).toHolomorphic z = 0 := toFunC_apply_of_notMem _ (not_lt.mp hz)
      have h2 : toFunC (u n).toHolomorphic z = 0 := toFunC_apply_of_notMem _ (not_lt.mp hz)
      simpa [h1, h2] using hε
  choose g hg using fun z ↦ cauchySeq_tendsto_of_complete (hpt z)
  have hloc : TendstoLocallyUniformlyOn (fun n z ↦ toFunC (u n).toHolomorphic z) g atTop
      (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK_sub hK_comp
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · simp [TendstoUniformlyOn]
    · obtain ⟨z₀, hz₀, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
      let r : ℝ := ‖z₀‖
      have hr0 : 0 ≤ r := norm_nonneg z₀
      have hr1 : r < 1 := mem_ball_zero_iff.mp (hK_sub hz₀)
      have hvr : 0 < v r := IsDiscWeight.pos r ⟨hr0, hr1⟩
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((ε / 2) * v r) (mul_pos (half_pos hε) hvr)
      refine eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
      have hzr : ‖z‖ ≤ r := hz₀_max hz
      have hle : ∀ m ≥ N, dist (toFunC (u m).toHolomorphic z)
          (toFunC (u n).toHolomorphic z) ≤ ε / 2 := fun m hm ↦ by
        have hdist := norm_toFunC_le_div_of_norm_le (u m - u n) hr0 hr1 hzr
        rw [toHolomorphic_sub, toFunC_sub] at hdist
        have hmn : ‖u m - u n‖ < (ε / 2) * v r := by simpa [dist_eq_norm] using hN m hm n hn
        rw [dist_eq_norm]
        calc ‖toFunC (u m).toHolomorphic z - toFunC (u n).toHolomorphic z‖
            ≤ ‖u m - u n‖ / v r := hdist
          _ ≤ ((ε / 2) * v r) / v r := div_le_div_of_nonneg_right hmn.le hvr.le
          _ = ε / 2 := mul_div_cancel_right₀ (ε / 2) hvr.ne'
      have hlim_dist : dist (g z) (toFunC (u n).toHolomorphic z) ≤ ε / 2 :=
        le_of_tendsto ((hg z).dist tendsto_const_nhds) (eventually_atTop.mpr ⟨N, hle⟩)
      exact hlim_dist.trans_lt (half_lt_self hε)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    hloc.differentiableOn (Eventually.of_forall fun n ↦ differentiableOn_toFunC (u n).toHolomorphic)
      isOpen_ball
  let f₀ : HolomorphicOnDisc := ofHolomorphicOn g hg_diff
  have hf₀_mem : f₀ ∈ weightedInftySubmodule v := by
    rw [mem_weightedInftySubmodule_iff, memWeightedInfty_iff]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
    refine ⟨‖u N‖ + 1, fun z hz ↦ ?_⟩
    have hvz : 0 ≤ v ‖z‖ := radialWeight_nonneg v hz
    have hpt_bound : ∀ m ≥ N, v ‖z‖ * ‖toFunC (u m).toHolomorphic z‖ ≤ ‖u N‖ + 1 := by
      intro m hm
      have h1 := radialWeight_mul_norm_le_norm (u m - u N) hz
      have h2 := radialWeight_mul_norm_le_norm (u N) hz
      rw [toHolomorphic_sub, toFunC_sub] at h1
      have htri : ‖toFunC (u m).toHolomorphic z‖ ≤
          ‖toFunC (u m).toHolomorphic z - toFunC (u N).toHolomorphic z‖ +
            ‖toFunC (u N).toHolomorphic z‖ := by
        simpa using norm_add_le
          (toFunC (u m).toHolomorphic z - toFunC (u N).toHolomorphic z)
          (toFunC (u N).toHolomorphic z)
      have hmN : ‖u m - u N‖ < 1 := by simpa [dist_eq_norm] using hN m hm N le_rfl
      calc v ‖z‖ * ‖toFunC (u m).toHolomorphic z‖
          ≤ v ‖z‖ * ‖toFunC (u m).toHolomorphic z - toFunC (u N).toHolomorphic z‖ +
              v ‖z‖ * ‖toFunC (u N).toHolomorphic z‖ := by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri hvz
        _ ≤ ‖u m - u N‖ + ‖u N‖ := add_le_add h1 h2
        _ ≤ ‖u N‖ + 1 := by linarith
    rw [toFunC_ofHolomorphicOn _ _ hz]
    exact le_of_tendsto (tendsto_const_nhds.mul (hg z).norm) (eventually_atTop.mpr ⟨N, hpt_bound⟩)
  let f : WeightedHolomorphicInfty v := ⟨⟨f₀, hf₀_mem⟩⟩
  refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : ‖u n - f‖ ≤ ε / 2 := by
    refine norm_le_iff.mpr fun z hz ↦ ?_
    have hvz : 0 ≤ v ‖z‖ := radialWeight_nonneg v hz
    rw [toHolomorphic_sub, toFunC_sub]
    change v ‖z‖ * ‖toFunC (u n).toHolomorphic z - toFunC f₀ z‖ ≤ ε / 2
    rw [toFunC_ofHolomorphicOn _ _ hz]
    have hpt_le : ∀ m ≥ N,
        v ‖z‖ * ‖toFunC (u n).toHolomorphic z - toFunC (u m).toHolomorphic z‖ ≤ ε / 2 := by
      intro m hm
      have h1 := radialWeight_mul_norm_le_norm (u n - u m) hz
      rw [toHolomorphic_sub, toFunC_sub] at h1
      have hnm : ‖u n - u m‖ ≤ ε / 2 := by simpa [dist_eq_norm] using (hN n hn m hm).le
      exact h1.trans hnm
    have hlim_sub : Tendsto
        (fun m ↦ v ‖z‖ * ‖toFunC (u n).toHolomorphic z - toFunC (u m).toHolomorphic z‖)
        atTop (𝓝 (v ‖z‖ * ‖toFunC (u n).toHolomorphic z - g z‖)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub (hg z)).norm
    exact le_of_tendsto hlim_sub (eventually_atTop.mpr ⟨N, hpt_le⟩)
  rw [dist_eq_norm]
  exact hle.trans_lt (half_lt_self hε)

end WeightedHolomorphicInfty

namespace WeightedHolomorphicInfty

/-- Polynomials belong to $H_v^\infty$ for every disc weight $v$. -/
theorem memWeightedInfty_ofPolynomial (v : ℝ → ℝ) [IsDiscWeight v] (p : Polynomial ℂ) :
    MemWeightedInfty v (ofPolynomial p) := by
  have hbdd : BddAbove ((fun z : ℂ ↦ ‖p.eval z‖) '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).bddAbove_image
      (Polynomial.continuous p).continuousOn.norm
  obtain ⟨M, hM⟩ := hbdd
  refine memWeightedInfty_iff.mpr ⟨v 0 * max M 0, fun z hz ↦ ?_⟩
  have hv0 : v ‖z‖ ≤ v 0 := IsDiscWeight.antitoneOn ⟨le_rfl, one_pos⟩ ⟨norm_nonneg z, hz⟩
    (norm_nonneg z)
  have hpz : ‖p.eval z‖ ≤ max M 0 :=
    (hM ⟨z, mem_closedBall_zero_iff.mpr hz.le, rfl⟩).trans (le_max_left _ _)
  rw [toFunC_ofPolynomial p hz]
  exact mul_le_mul hv0 hpz (norm_nonneg _) (IsDiscWeight.pos 0 ⟨le_rfl, one_pos⟩).le

/-- Canonical inclusion of polynomials into $H_v^\infty$. -/
noncomputable def ofPolynomialInfty (v : ℝ → ℝ) [IsDiscWeight v] (p : Polynomial ℂ) :
    WeightedHolomorphicInfty v :=
  ⟨⟨ofPolynomial p, memWeightedInfty_ofPolynomial v p⟩⟩

/-- Underlying holomorphic function of `ofPolynomialInfty v p`. -/
@[simp, grind =]
theorem toHolomorphic_ofPolynomialInfty (v : ℝ → ℝ) [IsDiscWeight v] (p : Polynomial ℂ) :
    (ofPolynomialInfty v p).toHolomorphic = ofPolynomial p := rfl

/-- The inclusion `toHolomorphic : H_v^\infty → H(\mathbb{D})` as a continuous $\mathbb{C}$-linear
map. -/
noncomputable def toHolomorphicCLM (v : ℝ → ℝ) [IsDiscWeight v] :
    WeightedHolomorphicInfty v →L[ℂ] HolomorphicOnDisc where
  toFun := toHolomorphic
  map_add' := toHolomorphic_add
  map_smul' := fun c f ↦ toHolomorphic_smul c f
  cont := by
    let _ : LocallyCompactSpace unitDisc := unitDisc.isOpen.locallyCompactSpace
    refine continuous_iff_continuousAt.mpr fun f ↦ ?_
    rw [ContinuousAt, tendsto_subtype_rng, ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
      tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · simp [TendstoUniformlyOn]
    · obtain ⟨z₀, hz₀, hz₀_max⟩ := hK.exists_isMaxOn hK_ne
        (continuous_norm.comp continuous_subtype_val).continuousOn
      let r : ℝ := ‖z₀.1‖
      have hr0 : 0 ≤ r := norm_nonneg z₀.1
      have hr1 : r < 1 := mem_unitDisc_iff.mp z₀.2
      have hvr : 0 < v r := IsDiscWeight.pos r ⟨hr0, hr1⟩
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds f (mul_pos hε hvr)] with g hg z hz
      have hzr : ‖z.1‖ ≤ r := hz₀_max hz
      have hdist := norm_toFunC_le_div_of_norm_le (g - f) hr0 hr1 hzr
      rw [toHolomorphic_sub, toFunC_sub, toFunC_apply_coe, toFunC_apply_coe] at hdist
      rw [Metric.mem_ball, dist_eq_norm] at hg
      rw [dist_comm, dist_eq_norm]
      calc ‖(g.toHolomorphic : C(unitDisc, ℂ)) z - (f.toHolomorphic : C(unitDisc, ℂ)) z‖
          ≤ ‖g - f‖ / v r := hdist
        _ < (ε * v r) / v r := div_lt_div_of_pos_right hg hvr
        _ = ε := mul_div_cancel_right₀ ε hvr.ne'

/-- Evaluation of `toHolomorphicCLM`. -/
@[simp, grind =]
theorem toHolomorphicCLM_apply (v : ℝ → ℝ) [IsDiscWeight v] (f : WeightedHolomorphicInfty v) :
    toHolomorphicCLM v f = f.toHolomorphic := rfl

/-- `toHolomorphicCLM v` is injective. -/
theorem toHolomorphicCLM_injective (v : ℝ → ℝ) [IsDiscWeight v] :
    Function.Injective (toHolomorphicCLM v) :=
  fun _ _ h ↦ ext h

/-- Boundedness criterion in $H_v^\infty$ via radial maximum modulus (Landau $O$ characterization):
$f \in H_v^\infty \iff \exists C \ge 0,\ \forall r \in [0, 1),\ M(f, r) \le C / v(r)$. -/
theorem memWeightedInfty_iff_maxModulus (v : ℝ → ℝ) [IsDiscWeight v] {f : HolomorphicOnDisc} :
    MemWeightedInfty v f ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ico (0 : ℝ) 1, maxModulus f r ≤ C / v r := by
  rw [memWeightedInfty_iff]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, fun r hr ↦ ?_⟩
    have hvr : 0 < v r := IsDiscWeight.pos r hr
    rw [le_div_iff₀ hvr]
    calc maxModulus f r * v r ≤ (max C 0 / v r) * v r := by
          refine mul_le_mul_of_nonneg_right ((maxModulus_le_iff f hr.1 hr.2).mpr fun z hz ↦ ?_)
            hvr.le
          rw [le_div_iff₀' hvr, ← hz]
          exact (hC z (hz.symm ▸ hr.2)).trans (le_max_left _ _)
      _ = max C 0 := div_mul_cancel₀ _ hvr.ne'
  · rintro ⟨C, _, hC⟩
    refine ⟨C, fun z hz ↦ ?_⟩
    have hzr : ‖z‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg z, hz⟩
    have hvr : 0 < v ‖z‖ := IsDiscWeight.pos ‖z‖ hzr
    have hmax := hC ‖z‖ hzr
    calc v ‖z‖ * ‖toFunC f z‖ ≤ v ‖z‖ * maxModulus f ‖z‖ :=
          mul_le_mul_of_nonneg_left (norm_le_maxModulus f hz) hvr.le
      _ ≤ v ‖z‖ * (C / v ‖z‖) := mul_le_mul_of_nonneg_left hmax hvr.le
      _ = C := mul_div_cancel₀ C hvr.ne'

/-- Closed-graph continuity criterion for linear maps into $H_v^\infty$ from a first-countable
Baire space (in particular any Fréchet space) when composition with `toHolomorphicCLM v` is
continuous. -/
theorem continuous_of_comp_toHolomorphicCLM {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [Module ℝ E] [IsScalarTower ℝ ℂ E] [FirstCountableTopology E] [BaireSpace E]
    {v : ℝ → ℝ} [IsDiscWeight v]
    (T : E →ₗ[ℂ] WeightedHolomorphicInfty v)
    (hcomp : Continuous (fun x : E ↦ toHolomorphicCLM v (T x))) : Continuous T := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have : ContinuousSMul ℝ (WeightedHolomorphicInfty v) := IsScalarTower.continuousSMul ℂ
  have : WebbedSpace ℝ (WeightedHolomorphicInfty v) :=
    WebbedSpace.of_complete_firstCountable_polynormable
  have hcl : IsClosed ((T.restrictScalars ℝ).graph : Set (E × WeightedHolomorphicInfty v)) := by
    have hcont : Continuous (fun p : E × WeightedHolomorphicInfty v ↦
        (toHolomorphicCLM v (T p.1), toHolomorphicCLM v p.2)) :=
      (hcomp.comp continuous_fst).prodMk ((toHolomorphicCLM v).continuous.comp continuous_snd)
    have hpre : ((T.restrictScalars ℝ).graph : Set (E × WeightedHolomorphicInfty v)) =
        (fun p : E × WeightedHolomorphicInfty v ↦
          (toHolomorphicCLM v (T p.1), toHolomorphicCLM v p.2)) ⁻¹'
            diagonal HolomorphicOnDisc := by
      ext ⟨x, y⟩
      simp only [mem_preimage, mem_diagonal_iff, SetLike.mem_coe, LinearMap.mem_graph_iff,
        LinearMap.coe_restrictScalars]
      exact ⟨fun h ↦ by rw [h], fun h ↦ (toHolomorphicCLM_injective v h).symm⟩
    rw [hpre]
    exact isClosed_diagonal.preimage hcont
  exact LinearMap.continuous_of_isClosed_graph_webbed (T.restrictScalars ℝ) hcl

end WeightedHolomorphicInfty

/-- Predicate that a function $g : \mathbb{C} \to \mathbb{R}$ vanishes at infinity on
$\mathbb{D}$: for every $\varepsilon > 0$ there exists a compact $K \subseteq \mathbb{D}$
such that $\lvert g(z) \rvert < \varepsilon$ for all $z \in \mathbb{D} \setminus K$. -/
def VanishesAtInftyOnDisc (g : ℂ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ball (0 : ℂ) 1 ∧
    ∀ z : ℂ, ‖z‖ < 1 → z ∉ K → |g z| < ε

/-- Definitional unfolding of `VanishesAtInftyOnDisc`. -/
theorem vanishesAtInftyOnDisc_def (g : ℂ → ℝ) :
    VanishesAtInftyOnDisc g =
      (∀ ε : ℝ, 0 < ε → ∃ K : Set ℂ, IsCompact K ∧ K ⊆ ball (0 : ℂ) 1 ∧
        ∀ z : ℂ, ‖z‖ < 1 → z ∉ K → |g z| < ε) := rfl

/-- Radial closed-subdisc characterization of `VanishesAtInftyOnDisc`: equivalently, for every
$\varepsilon > 0$ there is $r \in (0, 1)$ such that $\lvert g(z) \rvert < \varepsilon$ whenever
$r \le \lVert z \rVert < 1$. -/
theorem vanishesAtInftyOnDisc_iff_exists_radius (g : ℂ → ℝ) :
    VanishesAtInftyOnDisc g ↔
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ < 1 → |g z| < ε := by
  constructor
  · intro hg ε hε
    obtain ⟨K, hK_comp, hK_sub, hK_lt⟩ := hg ε hε
    rcases K.eq_empty_or_nonempty with rfl | hK_ne
    · refine ⟨1 / 2, by norm_num, by norm_num, fun z _ hz1 ↦ hK_lt z hz1 (by simp)⟩
    · obtain ⟨z₀, hz₀, hz₀_max⟩ := hK_comp.exists_isMaxOn hK_ne continuous_norm.continuousOn
      let r : ℝ := max (1 / 2) ((‖z₀‖ + 1) / 2)
      have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hK_sub hz₀)
      have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
      refine ⟨r, hr_pos, hr1, fun z hzr hz1 ↦ hK_lt z hz1 fun hzK ↦ ?_⟩
      have hle : ‖z‖ ≤ ‖z₀‖ := hz₀_max hzK
      have hhalf : (‖z₀‖ + 1) / 2 ≤ r := le_max_right _ _
      linarith
  · intro hg ε hε
    obtain ⟨r, hr0, hr1, hr_lt⟩ := hg ε hε
    refine ⟨closedBall (0 : ℂ) r, isCompact_closedBall 0 r, closedBall_subset_ball hr1,
      fun z hz1 hzK ↦ ?_⟩
    rw [mem_closedBall_zero_iff, not_le] at hzK
    exact hr_lt z hzK.le hz1

/-- Cocompact-filter equivalence for `VanishesAtInftyOnDisc`: $g$ vanishes at infinity on
$\mathbb{D}$ iff $(z : \mathrm{unitDisc}) \mapsto g(z)$ tends to $0$ along `cocompact unitDisc`. -/
theorem vanishesAtInftyOnDisc_iff_tendsto_cocompact (g : ℂ → ℝ) :
    VanishesAtInftyOnDisc g ↔
      Tendsto (fun z : unitDisc ↦ g z.1) (cocompact unitDisc) (𝓝 (0 : ℝ)) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro hg ε hε
    obtain ⟨K, hK_comp, hK_sub, hK_lt⟩ := hg ε hε
    let K' : Set unitDisc := Subtype.val ⁻¹' K
    have him : Subtype.val '' K' = K := by
      ext z
      simp only [mem_image, mem_preimage, K']
      exact ⟨fun ⟨w, hw, hzw⟩ ↦ hzw ▸ hw, fun hz ↦ ⟨⟨z, hK_sub hz⟩, hz, rfl⟩⟩
    have hK'_comp : IsCompact K' :=
      (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (him ▸ hK_comp)
    refine Filter.mem_of_superset hK'_comp.compl_mem_cocompact fun z hz ↦ ?_
    rw [mem_compl_iff] at hz
    change dist (g z.1) 0 < ε
    rw [Real.dist_eq, sub_zero]
    exact hK_lt z.1 (mem_unitDisc_iff.mp z.2) hz
  · intro hg ε hε
    obtain ⟨K', hK'_comp, hK'_lt⟩ := mem_cocompact.mp (hg ε hε)
    refine ⟨Subtype.val '' K', hK'_comp.image continuous_subtype_val,
      fun _ ⟨w, _, hw⟩ ↦ hw ▸ mem_ball_zero_iff.mpr (mem_unitDisc_iff.mp w.2),
      fun z hz1 hzK ↦ ?_⟩
    let w : unitDisc := ⟨z, mem_unitDisc_iff.mpr hz1⟩
    have hwK : w ∉ K' := fun hw ↦ hzK ⟨w, hw, rfl⟩
    simpa [Real.dist_eq] using hK'_lt hwK

/-- Membership predicate for $H_v^0$: $v \lvert f \rvert$ vanishes at infinity on $\mathbb{D}$. -/
def MemWeightedZero (v : ℝ → ℝ) (f : HolomorphicOnDisc) : Prop :=
  VanishesAtInftyOnDisc (fun z : ℂ ↦ radialWeight v z * ‖toFunC f z‖)

/-- Definitional unfolding of `MemWeightedZero`. -/
theorem memWeightedZero_def (v : ℝ → ℝ) (f : HolomorphicOnDisc) :
    MemWeightedZero v f = VanishesAtInftyOnDisc (fun z : ℂ ↦ radialWeight v z * ‖toFunC f z‖) :=
  rfl

/-- Characterization of $H_v^0$ via radial limit $\lim_{r \to 1^-} v(r) M(f, r) = 0$
(Landau $o(1/v(r))$). -/
theorem memWeightedZero_iff_tendsto_maxModulus (v : ℝ → ℝ) [IsDiscWeight v]
    {f : HolomorphicOnDisc} :
    MemWeightedZero v f ↔
      Tendsto (fun r : ℝ ↦ v r * maxModulus f r) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
  rw [memWeightedZero_def, vanishesAtInftyOnDisc_iff_exists_radius, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro h ε hε
    obtain ⟨r, hr0, hr1, hr_lt⟩ := h ε hε
    refine ⟨1 - r, sub_pos.mpr hr1, fun t ht_mem ht_dist ↦ ?_⟩
    have ht_lt : t < 1 := ht_mem
    have ht_gt : r < t := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt), neg_sub] at ht_dist
      linarith
    have htr0 : 0 ≤ t := hr0.le.trans ht_gt.le
    obtain ⟨z, hz_sph, hz_max⟩ := exists_mem_sphere_norm_eq_maxModulus f htr0 ht_lt
    have hzn : ‖z‖ = t := mem_sphere_zero_iff_norm.mp hz_sph
    have hpt := hr_lt z (hzn ▸ ht_gt.le) (hzn ▸ ht_lt)
    have hvt : 0 < v t := IsDiscWeight.pos t ⟨htr0, ht_lt⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hvt.le (maxModulus_nonneg f htr0 ht_lt))]
    rw [radialWeight_apply, hzn, abs_of_nonneg (mul_nonneg hvt.le (norm_nonneg _))] at hpt
    simpa [hz_max] using hpt
  · intro h ε hε
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := h ε hε
    let r : ℝ := max (1 / 2) (1 - δ / 2)
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
    refine ⟨r, hr0, hr1, fun z hzr hz1 ↦ ?_⟩
    have hzn_mem : ‖z‖ ∈ Iio (1 : ℝ) := hz1
    have hzn_dist : dist ‖z‖ 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz1), neg_sub]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
    have hlim := hδ_lt hzn_mem hzn_dist
    have hvz : 0 < radialWeight v z := radialWeight_pos v hz1
    have hvz' : 0 < v ‖z‖ := IsDiscWeight.pos ‖z‖ ⟨norm_nonneg z, hz1⟩
    have hmax_nn : 0 ≤ maxModulus f ‖z‖ := maxModulus_nonneg f (norm_nonneg z) hz1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hvz'.le hmax_nn)] at hlim
    rw [radialWeight_apply, abs_of_nonneg (mul_nonneg hvz'.le (norm_nonneg _))]
    calc v ‖z‖ * ‖toFunC f z‖ ≤ v ‖z‖ * maxModulus f ‖z‖ :=
          mul_le_mul_of_nonneg_left (norm_le_maxModulus f hz1) hvz'.le
      _ < ε := hlim

/-- Every function in $H_v^0$ belongs to $H_v^\infty$. -/
theorem MemWeightedZero.memWeightedInfty {v : ℝ → ℝ} [IsDiscWeight v] {f : HolomorphicOnDisc}
    (hf : MemWeightedZero v f) : MemWeightedInfty v f := by
  obtain ⟨r, hr0, hr1, hr_lt⟩ :=
    (vanishesAtInftyOnDisc_iff_exists_radius _).mp hf 1 one_pos
  have hcomp : BddAbove ((fun z : ℂ ↦ v ‖z‖ * ‖toFunC f z‖) '' closedBall (0 : ℂ) r) := by
    have hcont : ContinuousOn (fun z : ℂ ↦ v ‖z‖ * ‖toFunC f z‖) (closedBall (0 : ℂ) r) :=
      ((radialWeight_continuousOn v).mono (closedBall_subset_ball hr1)).mul
        ((continuousOn_toFunC f).mono (closedBall_subset_ball hr1)).norm
    exact (isCompact_closedBall (0 : ℂ) r).bddAbove_image hcont
  obtain ⟨M, hM⟩ := hcomp
  refine memWeightedInfty_iff.mpr ⟨max M 1, fun z hz ↦ ?_⟩
  by_cases hzr : ‖z‖ ≤ r
  · exact (hM ⟨z, mem_closedBall_zero_iff.mpr hzr, rfl⟩).trans (le_max_left _ _)
  · have hlt := hr_lt z (not_le.mp hzr).le hz
    have hnn : 0 ≤ v ‖z‖ * ‖toFunC f z‖ :=
      mul_nonneg (radialWeight_nonneg v hz) (norm_nonneg _)
    rw [radialWeight_apply, abs_of_nonneg hnn] at hlt
    exact hlt.le.trans (le_max_right _ _)

/-- Polynomials belong to $H_v^0$ for every disc weight $v$. -/
theorem memWeightedZero_ofPolynomial (v : ℝ → ℝ) [IsDiscWeight v] (p : Polynomial ℂ) :
    MemWeightedZero v (ofPolynomial p) := by
  have hbdd : BddAbove ((fun z : ℂ ↦ ‖p.eval z‖) '' closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).bddAbove_image (Polynomial.continuous p).continuousOn.norm
  obtain ⟨M, hM⟩ := hbdd
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [memWeightedZero_def, vanishesAtInftyOnDisc_iff_exists_radius]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (IsDiscWeight.tendsto_zero (v := v)) (ε / M') (div_pos hε hM'_pos)
  let r : ℝ := max (1 / 2) (1 - δ / 2)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨r, hr0, hr1, fun z hzr hz1 ↦ ?_⟩
  have hz_dist : dist ‖z‖ 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz1), neg_sub]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)]
  have hvz_lt := hδ hz1 hz_dist
  have hvz : 0 < v ‖z‖ := IsDiscWeight.pos ‖z‖ ⟨norm_nonneg z, hz1⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hvz] at hvz_lt
  have hpz : ‖toFunC (ofPolynomial p) z‖ ≤ M' := by
    rw [toFunC_ofPolynomial p hz1]
    exact (hM ⟨z, mem_closedBall_zero_iff.mpr hz1.le, rfl⟩).trans (le_max_left _ _)
  have hnn : 0 ≤ radialWeight v z * ‖toFunC (ofPolynomial p) z‖ :=
    mul_nonneg hvz.le (norm_nonneg _)
  rw [abs_of_nonneg hnn, radialWeight_apply]
  calc v ‖z‖ * ‖toFunC (ofPolynomial p) z‖ ≤ v ‖z‖ * M' := mul_le_mul_of_nonneg_left hpz hvz.le
    _ < (ε / M') * M' := mul_lt_mul_of_pos_right hvz_lt hM'_pos
    _ = ε := div_mul_cancel₀ ε hM'_pos.ne'

/-- Complex submodule of $H_v^\infty$ corresponding to $H_v^0$. -/
noncomputable def weightedZeroSubmodule (v : ℝ → ℝ) [IsDiscWeight v] :
    Submodule ℂ (WeightedHolomorphicInfty v) where
  carrier := {f | MemWeightedZero v f.toHolomorphic}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, WeightedHolomorphicInfty.toHolomorphic_zero, memWeightedZero_def,
      vanishesAtInftyOnDisc_iff_exists_radius]
    intro ε hε
    exact ⟨1 / 2, by norm_num, by norm_num, fun z _ _ ↦ by simpa [toFunC_zero] using hε⟩
  add_mem' {f g} hf hg := by
    change MemWeightedZero v f.toHolomorphic at hf
    change MemWeightedZero v g.toHolomorphic at hg
    change MemWeightedZero v (f + g).toHolomorphic
    rw [WeightedHolomorphicInfty.toHolomorphic_add]
    rw [memWeightedZero_def, vanishesAtInftyOnDisc_iff_exists_radius] at hf hg ⊢
    intro ε hε
    obtain ⟨r₁, hr₁0, hr₁1, hr₁⟩ := hf (ε / 2) (half_pos hε)
    obtain ⟨r₂, hr₂0, hr₂1, hr₂⟩ := hg (ε / 2) (half_pos hε)
    refine ⟨max r₁ r₂, lt_of_lt_of_le hr₁0 (le_max_left _ _), max_lt hr₁1 hr₂1,
      fun z hzr hz1 ↦ ?_⟩
    have h1 := hr₁ z ((le_max_left r₁ r₂).trans hzr) hz1
    have h2 := hr₂ z ((le_max_right r₁ r₂).trans hzr) hz1
    have hvz : 0 ≤ radialWeight v z := radialWeight_nonneg v hz1
    have hnn1 : 0 ≤ radialWeight v z * ‖toFunC f.toHolomorphic z‖ :=
      mul_nonneg hvz (norm_nonneg _)
    have hnn2 : 0 ≤ radialWeight v z * ‖toFunC g.toHolomorphic z‖ :=
      mul_nonneg hvz (norm_nonneg _)
    have hnn : 0 ≤ radialWeight v z * ‖toFunC (f.toHolomorphic + g.toHolomorphic) z‖ :=
      mul_nonneg hvz (norm_nonneg _)
    rw [abs_of_nonneg hnn1] at h1
    rw [abs_of_nonneg hnn2] at h2
    rw [abs_of_nonneg hnn, toFunC_add]
    calc radialWeight v z * ‖toFunC f.toHolomorphic z + toFunC g.toHolomorphic z‖
        ≤ radialWeight v z * (‖toFunC f.toHolomorphic z‖ + ‖toFunC g.toHolomorphic z‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) hvz
      _ = radialWeight v z * ‖toFunC f.toHolomorphic z‖ +
            radialWeight v z * ‖toFunC g.toHolomorphic z‖ := mul_add _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  smul_mem' c {f} hf := by
    change MemWeightedZero v f.toHolomorphic at hf
    change MemWeightedZero v (c • f).toHolomorphic
    rw [WeightedHolomorphicInfty.toHolomorphic_smul]
    rw [memWeightedZero_def, vanishesAtInftyOnDisc_iff_exists_radius] at hf ⊢
    intro ε hε
    let M : ℝ := ‖c‖ + 1
    have hM : 0 < M := by positivity
    obtain ⟨r, hr0, hr1, hr⟩ := hf (ε / M) (div_pos hε hM)
    refine ⟨r, hr0, hr1, fun z hzr hz1 ↦ ?_⟩
    have h1 := hr z hzr hz1
    have hvz : 0 ≤ radialWeight v z := radialWeight_nonneg v hz1
    have hnn1 : 0 ≤ radialWeight v z * ‖toFunC f.toHolomorphic z‖ :=
      mul_nonneg hvz (norm_nonneg _)
    have hnn : 0 ≤ radialWeight v z * ‖toFunC (c • f.toHolomorphic) z‖ :=
      mul_nonneg hvz (norm_nonneg _)
    rw [abs_of_nonneg hnn1] at h1
    rw [abs_of_nonneg hnn, toFunC_smul, norm_mul]
    calc radialWeight v z * (‖c‖ * ‖toFunC f.toHolomorphic z‖)
        = ‖c‖ * (radialWeight v z * ‖toFunC f.toHolomorphic z‖) := by ring
      _ ≤ M * (radialWeight v z * ‖toFunC f.toHolomorphic z‖) :=
          mul_le_mul_of_nonneg_right (lt_add_one ‖c‖).le hnn1
      _ < M * (ε / M) := mul_lt_mul_of_pos_left h1 hM
      _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Membership in `weightedZeroSubmodule v`. -/
@[simp, grind =]
theorem mem_weightedZeroSubmodule_iff (v : ℝ → ℝ) [IsDiscWeight v]
    {f : WeightedHolomorphicInfty v} :
    f ∈ weightedZeroSubmodule v ↔ MemWeightedZero v f.toHolomorphic := Iff.rfl

/-- `weightedZeroSubmodule v` is closed in `WeightedHolomorphicInfty v`. -/
theorem isClosed_weightedZeroSubmodule (v : ℝ → ℝ) [IsDiscWeight v] :
    IsClosed (weightedZeroSubmodule v : Set (WeightedHolomorphicInfty v)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu huf
  change MemWeightedZero v f.toHolomorphic
  rw [memWeightedZero_def, vanishesAtInftyOnDisc_iff_exists_radius]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp huf (ε / 2) (half_pos hε)
  have huN : MemWeightedZero v (u N).toHolomorphic := (mem_weightedZeroSubmodule_iff v).mp (hu N)
  obtain ⟨r, hr0, hr1, hr⟩ := (vanishesAtInftyOnDisc_iff_exists_radius _).mp huN (ε / 2)
    (half_pos hε)
  refine ⟨r, hr0, hr1, fun z hzr hz1 ↦ ?_⟩
  have h1 := hr z hzr hz1
  have hvz : 0 ≤ radialWeight v z := radialWeight_nonneg v hz1
  rw [abs_of_nonneg (mul_nonneg hvz (norm_nonneg _))] at h1 ⊢
  have hdiff : radialWeight v z * ‖toFunC f.toHolomorphic z - toFunC (u N).toHolomorphic z‖ <
      ε / 2 := by
    have h2 := WeightedHolomorphicInfty.radialWeight_mul_norm_le_norm (f - u N) hz1
    rw [WeightedHolomorphicInfty.toHolomorphic_sub, toFunC_sub] at h2
    have hd : ‖f - u N‖ < ε / 2 := by
      simpa [dist_eq_norm, norm_sub_rev] using hN N le_rfl
    exact h2.trans_lt hd
  have htri : ‖toFunC f.toHolomorphic z‖ ≤
      ‖toFunC f.toHolomorphic z - toFunC (u N).toHolomorphic z‖ +
        ‖toFunC (u N).toHolomorphic z‖ := by
    simpa using norm_add_le (toFunC f.toHolomorphic z - toFunC (u N).toHolomorphic z)
      (toFunC (u N).toHolomorphic z)
  calc radialWeight v z * ‖toFunC f.toHolomorphic z‖
      ≤ radialWeight v z * (‖toFunC f.toHolomorphic z - toFunC (u N).toHolomorphic z‖ +
          ‖toFunC (u N).toHolomorphic z‖) := mul_le_mul_of_nonneg_left htri hvz
    _ = radialWeight v z * ‖toFunC f.toHolomorphic z - toFunC (u N).toHolomorphic z‖ +
          radialWeight v z * ‖toFunC (u N).toHolomorphic z‖ := mul_add _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff h1
    _ = ε := add_halves ε

/-- The little weighted Banach space $H_v^0$ as a closed subspace of $H_v^\infty$. -/
abbrev WeightedHolomorphicZero (v : ℝ → ℝ) [IsDiscWeight v] : Type :=
  ↥(weightedZeroSubmodule v)

/-- $H_v^0$ is a Banach space (`CompleteSpace`). -/
instance instCompleteSpaceWeightedHolomorphicZero (v : ℝ → ℝ) [IsDiscWeight v] :
    CompleteSpace (WeightedHolomorphicZero v) :=
  (isClosed_weightedZeroSubmodule v).completeSpace_coe

/-- Canonical inclusion of polynomials into $H_v^0$. -/
noncomputable def ofPolynomialZero (v : ℝ → ℝ) [IsDiscWeight v] (p : Polynomial ℂ) :
    WeightedHolomorphicZero v :=
  ⟨WeightedHolomorphicInfty.ofPolynomialInfty v p,
    (mem_weightedZeroSubmodule_iff v).mpr (memWeightedZero_ofPolynomial v p)⟩

/-- Density of polynomials in $H_v^0$, equivalently $H_v^0$ is the closure of polynomials in
$H_v^\infty$: for $f \in H_v^0$, the dilations $f_s(z) = f(sz)$ ($s \in (0, 1)$) converge to
$f$ in $H_v^\infty$ and each $f_s$ is approximated uniformly on $\mathbb{D}$ by Taylor partial sums
(hence by polynomials in $H_v^\infty$). -/
theorem closure_range_ofPolynomialInfty_eq_weightedZero (v : ℝ → ℝ) [IsDiscWeight v] :
    closure (Set.range (WeightedHolomorphicInfty.ofPolynomialInfty v)) =
      (weightedZeroSubmodule v : Set (WeightedHolomorphicInfty v)) := by
  apply le_antisymm
  · refine closure_minimal ?_ (isClosed_weightedZeroSubmodule v)
    rintro _ ⟨p, rfl⟩
    exact (mem_weightedZeroSubmodule_iff v).mpr (memWeightedZero_ofPolynomial v p)
  · intro f hf
    rw [Metric.mem_closure_iff]
    intro ε hε
    change MemWeightedZero v f.toHolomorphic at hf
    obtain ⟨r₀, hr₀0, hr₀1, hr₀⟩ := (vanishesAtInftyOnDisc_iff_exists_radius _).mp hf (ε / 4)
      (by positivity)
    let R : ℝ := (r₀ + 1) / 2
    have hR0 : r₀ < R := by dsimp [R]; linarith
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hR_pos : 0 < R := hr₀0.trans hR0
    have hcont_sub : ContinuousOn (fun z : ℂ ↦ toFunC f.toHolomorphic z) (closedBall (0 : ℂ) R) :=
      (continuousOn_toFunC f.toHolomorphic).mono (closedBall_subset_ball hR1)
    have hunif : UniformContinuousOn (toFunC f.toHolomorphic) (closedBall (0 : ℂ) R) :=
      (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous hcont_sub
    have hv0 : 0 < v 0 := IsDiscWeight.pos 0 ⟨le_rfl, one_pos⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / (4 * v 0))
      (div_pos hε (by positivity))
    let s : ℝ := max (max (1 / 2) (r₀ / R)) (1 - min (δ / 2) ((1 - R) / 2))
    have hs_half : (1 / 2 : ℝ) ≤ s := (le_max_left _ _).trans (le_max_left _ _)
    have hs_pos : 0 < s := by linarith
    have hrs : r₀ / R ≤ s := (le_max_right _ _).trans (le_max_left _ _)
    have hmin_pos : 0 < min (δ / 2) ((1 - R) / 2) := lt_min (half_pos hδ_pos)
      (half_pos (sub_pos.mpr hR1))
    have hs1 : s < 1 :=
      max_lt (max_lt (by norm_num) ((div_lt_one hR_pos).mpr hR0)) (by linarith)
    have h1s : 1 - s < δ := by
      have h1 : 1 - s ≤ min (δ / 2) ((1 - R) / 2) := by
        linarith [le_max_right (max (1 / 2 : ℝ) (r₀ / R)) (1 - min (δ / 2) ((1 - R) / 2))]
      linarith [h1.trans (min_le_left _ _)]
    let fs_fun : ℂ → ℂ := fun z ↦ toFunC f.toHolomorphic ((s : ℂ) * z)
    have hfs_diff : DifferentiableOn ℂ fs_fun (ball (0 : ℂ) 1) := by
      refine (differentiableOn_toFunC f.toHolomorphic).comp
        (differentiable_const (s : ℂ) |>.mul differentiable_id).differentiableOn fun z hz ↦ ?_
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      calc s * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hs1.le (norm_nonneg z)
        _ = ‖z‖ := one_mul _
        _ < 1 := mem_ball_zero_iff.mp hz
    let f₀s : HolomorphicOnDisc := ofHolomorphicOn fs_fun hfs_diff
    have hfs_in_infty : MemWeightedInfty v f₀s := by
      refine memWeightedInfty_iff.mpr ⟨v 0 * maxModulus f.toHolomorphic s, fun z hz ↦ ?_⟩
      have hsz : ‖(s : ℂ) * z‖ ≤ s := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        exact mul_le_of_le_one_right hs_pos.le hz.le
      have hvz : v ‖z‖ ≤ v 0 := IsDiscWeight.antitoneOn ⟨le_rfl, one_pos⟩ ⟨norm_nonneg z, hz⟩
        (norm_nonneg z)
      rw [toFunC_ofHolomorphicOn _ _ hz]
      exact mul_le_mul hvz (norm_le_maxModulus_of_norm_le f.toHolomorphic hsz hs1)
        (norm_nonneg _) hv0.le
    let fs : WeightedHolomorphicInfty v := ⟨⟨f₀s, hfs_in_infty⟩⟩
    have hdist_f_fs : ‖f - fs‖ ≤ ε / 2 := by
      refine WeightedHolomorphicInfty.norm_le_iff.mpr fun z hz ↦ ?_
      rw [WeightedHolomorphicInfty.toHolomorphic_sub, toFunC_sub]
      change v ‖z‖ * ‖toFunC f.toHolomorphic z - toFunC f₀s z‖ ≤ ε / 2
      rw [toFunC_ofHolomorphicOn _ _ hz]
      by_cases hzR : ‖z‖ ≤ R
      · have hvz : v ‖z‖ ≤ v 0 := IsDiscWeight.antitoneOn ⟨le_rfl, one_pos⟩ ⟨norm_nonneg z, hz⟩
          (norm_nonneg z)
        have hsz_mem : (s : ℂ) * z ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          exact (mul_le_of_le_one_left (norm_nonneg z) hs1.le).trans hzR
        have hz_mem : z ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.mpr hzR
        have hsz_dist : dist ((s : ℂ) * z) z < δ := by
          rw [dist_eq_norm, show (s : ℂ) * z - z = ((s - 1 : ℝ) : ℂ) * z by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hs1), neg_sub]
          calc (1 - s) * ‖z‖ ≤ (1 - s) * 1 := mul_le_mul_of_nonneg_left hz.le (by linarith)
            _ = 1 - s := mul_one _
            _ < δ := h1s
        have hfz_diff := hδ ((s : ℂ) * z) hsz_mem z hz_mem hsz_dist
        rw [dist_comm, dist_eq_norm] at hfz_diff
        calc v ‖z‖ * ‖toFunC f.toHolomorphic z - toFunC f.toHolomorphic ((s : ℂ) * z)‖
            ≤ v 0 * (ε / (4 * v 0)) :=
              mul_le_mul hvz hfz_diff.le (norm_nonneg _) hv0.le
          _ = ε / 4 := by field_simp [hv0.ne']
          _ ≤ ε / 2 := by linarith
      · have hzR_gt : R < ‖z‖ := not_le.mp hzR
        have h1 : radialWeight v z * ‖toFunC f.toHolomorphic z‖ < ε / 4 := by
          have := hr₀ z (hR0.le.trans hzR_gt.le) hz
          rwa [abs_of_nonneg (mul_nonneg (radialWeight_nonneg v hz) (norm_nonneg _))] at this
        have hsz_norm : ‖(s : ℂ) * z‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          calc s * ‖z‖ < 1 * ‖z‖ := mul_lt_mul_of_pos_right hs1 (by linarith [hr₀0, hR0, hzR_gt])
            _ = ‖z‖ := one_mul _
            _ < 1 := hz
        have hsz_ge : r₀ ≤ ‖(s : ℂ) * z‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          calc r₀ = (r₀ / R) * R := by field_simp [hR_pos.ne']
            _ ≤ s * R := mul_le_mul_of_nonneg_right hrs hR_pos.le
            _ ≤ s * ‖z‖ := mul_le_mul_of_nonneg_left hzR_gt.le hs_pos.le
        have hv_mono : v ‖z‖ ≤ v ‖(s : ℂ) * z‖ := by
          refine IsDiscWeight.antitoneOn ⟨norm_nonneg _, hsz_norm⟩ ⟨norm_nonneg z, hz⟩ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          exact mul_le_of_le_one_left (norm_nonneg z) hs1.le
        have h2 : radialWeight v z * ‖toFunC f.toHolomorphic ((s : ℂ) * z)‖ < ε / 4 := by
          have hsz_lt := hr₀ ((s : ℂ) * z) hsz_ge hsz_norm
          rw [abs_of_nonneg (mul_nonneg (radialWeight_nonneg v hsz_norm) (norm_nonneg _))] at hsz_lt
          calc radialWeight v z * ‖toFunC f.toHolomorphic ((s : ℂ) * z)‖
              = v ‖z‖ * ‖toFunC f.toHolomorphic ((s : ℂ) * z)‖ := rfl
            _ ≤ v ‖(s : ℂ) * z‖ * ‖toFunC f.toHolomorphic ((s : ℂ) * z)‖ :=
                mul_le_mul_of_nonneg_right hv_mono (norm_nonneg _)
            _ < ε / 4 := hsz_lt
        calc v ‖z‖ * ‖toFunC f.toHolomorphic z - toFunC f.toHolomorphic ((s : ℂ) * z)‖
            ≤ v ‖z‖ * (‖toFunC f.toHolomorphic z‖ +
                ‖toFunC f.toHolomorphic ((s : ℂ) * z)‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (radialWeight_nonneg v hz)
          _ = radialWeight v z * ‖toFunC f.toHolomorphic z‖ +
                radialWeight v z * ‖toFunC f.toHolomorphic ((s : ℂ) * z)‖ := mul_add _ _ _
          _ ≤ ε / 4 + ε / 4 := add_le_add h1.le h2.le
          _ = ε / 2 := by ring
    have htend := tendstoUniformlyOn_taylorPartialSum f.toHolomorphic hs_pos.le hs1
    rw [Metric.tendstoUniformlyOn_iff] at htend
    obtain ⟨N, hN⟩ := (htend (ε / (4 * v 0)) (div_pos hε (by positivity))).exists_forall_of_atTop
    let p : Polynomial ℂ :=
      ∑ n ∈ Finset.range N, Polynomial.C (taylorCoeff f.toHolomorphic n * (s : ℂ) ^ n) *
        Polynomial.X ^ n
    refine ⟨WeightedHolomorphicInfty.ofPolynomialInfty v p, mem_range_self p, ?_⟩
    have hdist_fs_p : ‖fs - WeightedHolomorphicInfty.ofPolynomialInfty v p‖ ≤ ε / 4 := by
      refine WeightedHolomorphicInfty.norm_le_iff.mpr fun z hz ↦ ?_
      rw [WeightedHolomorphicInfty.toHolomorphic_sub, toFunC_sub,
        WeightedHolomorphicInfty.toHolomorphic_ofPolynomialInfty, toFunC_ofPolynomial p hz]
      change v ‖z‖ * ‖toFunC f₀s z - p.eval z‖ ≤ ε / 4
      rw [toFunC_ofHolomorphicOn _ _ hz]
      have hsz_mem : (s : ℂ) * z ∈ closedBall (0 : ℂ) s := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        exact mul_le_of_le_one_right hs_pos.le hz.le
      have hp_eval : p.eval z =
          ∑ n ∈ Finset.range N, taylorCoeff f.toHolomorphic n * ((s : ℂ) * z) ^ n := by
        simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_pow]; ring
      have htail := hN N le_rfl ((s : ℂ) * z) hsz_mem
      rw [dist_eq_norm, ← hp_eval] at htail
      have hvz : v ‖z‖ ≤ v 0 := IsDiscWeight.antitoneOn ⟨le_rfl, one_pos⟩ ⟨norm_nonneg z, hz⟩
        (norm_nonneg z)
      calc v ‖z‖ * ‖toFunC f.toHolomorphic ((s : ℂ) * z) - p.eval z‖
          ≤ v 0 * (ε / (4 * v 0)) := mul_le_mul hvz htail.le (norm_nonneg _) hv0.le
        _ = ε / 4 := by field_simp [hv0.ne']
    rw [dist_eq_norm]
    have htri : ‖WeightedHolomorphicInfty.ofPolynomialInfty v p - f‖ < ε := by
      rw [norm_sub_rev]
      calc ‖f - WeightedHolomorphicInfty.ofPolynomialInfty v p‖
          = ‖(f - fs) + (fs - WeightedHolomorphicInfty.ofPolynomialInfty v p)‖ := by
            congr 1; abel
        _ ≤ ‖f - fs‖ + ‖fs - WeightedHolomorphicInfty.ofPolynomialInfty v p‖ := norm_add_le _ _
        _ ≤ ε / 2 + ε / 4 := add_le_add hdist_f_fs hdist_fs_p
        _ < ε := by linarith
    simpa [norm_sub_rev] using htri

/-- Polynomials are dense in $H_v^0$. -/
theorem denseRange_ofPolynomialZero (v : ℝ → ℝ) [IsDiscWeight v] :
    DenseRange (ofPolynomialZero v) := by
  rw [DenseRange, dense_iff_closure_eq, eq_univ_iff_forall]
  rintro ⟨f, hf⟩
  have hcl : f ∈ closure (Set.range (WeightedHolomorphicInfty.ofPolynomialInfty v)) :=
    (closure_range_ofPolynomialInfty_eq_weightedZero v).symm ▸ hf
  rw [Metric.mem_closure_iff] at hcl ⊢
  intro ε hε
  obtain ⟨g, ⟨p, rfl⟩, hgp⟩ := hcl ε hε
  exact ⟨ofPolynomialZero v p, mem_range_self p, hgp⟩

/-- Pointwise Cauchy/Schwarz Lipschitz bound on a ball `ball c δ` inside $\mathbb{D}$ for
elements of `WeightedHolomorphicInfty v` of norm at most `R`. -/
private lemma dist_toFunC_le_of_ball_subset (v : ℝ → ℝ) [IsDiscWeight v]
    {f : WeightedHolomorphicInfty v} {R : ℝ} (hf : ‖f‖ ≤ R)
    {c z : ℂ} {δ r : ℝ} (hδ : 0 < δ) (hr1 : r < 1) (hball : ball c δ ⊆ closedBall (0 : ℂ) r)
    (hz : dist z c < δ) :
    dist (toFunC f.toHolomorphic z) (toFunC f.toHolomorphic c) ≤
      2 * (max R 0 / v r) / δ * dist z c := by
  have hr0 : 0 ≤ r := (norm_nonneg c).trans (mem_closedBall_zero_iff.mp
    (hball (mem_ball_self hδ)))
  have hvr : 0 < v r := IsDiscWeight.pos r ⟨hr0, hr1⟩
  let M : ℝ := max R 0 / v r
  have hc_mem : c ∈ ball c δ := mem_ball_self hδ
  have hball_disc : ball c δ ⊆ ball (0 : ℂ) 1 := hball.trans (closedBall_subset_ball hr1)
  have hmaps : MapsTo (toFunC f.toHolomorphic) (ball c δ)
      (closedBall (toFunC f.toHolomorphic c) (2 * M)) := by
    intro w hw
    have hw_r : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp (hball hw)
    have hc_r : ‖c‖ ≤ r := mem_closedBall_zero_iff.mp (hball hc_mem)
    have hw_bd : ‖toFunC f.toHolomorphic w‖ ≤ M :=
      (WeightedHolomorphicInfty.norm_toFunC_le_div_of_norm_le f hr0 hr1 hw_r).trans
        (div_le_div_of_nonneg_right (hf.trans (le_max_left _ _)) hvr.le)
    have hc_bd : ‖toFunC f.toHolomorphic c‖ ≤ M :=
      (WeightedHolomorphicInfty.norm_toFunC_le_div_of_norm_le f hr0 hr1 hc_r).trans
        (div_le_div_of_nonneg_right (hf.trans (le_max_left _ _)) hvr.le)
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  simpa [M, mul_assoc] using Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((differentiableOn_toFunC f.toHolomorphic).mono hball_disc) hmaps (mem_ball.mpr hz)

/-- Montel compactness criterion on $H(\mathbb{D})$: every subset $B \subseteq H_v^\infty$ bounded
in $\lVert \cdot \rVert_v$ has compact closure in $H(\mathbb{D})$. -/
theorem isCompact_closure_image_toHolomorphic (v : ℝ → ℝ) [IsDiscWeight v] (R : ℝ) :
    IsCompact (closure (WeightedHolomorphicInfty.toHolomorphicCLM v ''
      Metric.closedBall (0 : WeightedHolomorphicInfty v) R)) := by
  let S : Set (WeightedHolomorphicInfty v) := Metric.closedBall (0 : WeightedHolomorphicInfty v) R
  let φ : S → C(unitDisc, ℂ) := fun f ↦ (f.1.toHolomorphic : C(unitDisc, ℂ))
  have hφ_eq : Equicontinuous fun f : S ↦ ⇑(φ f) := by
    intro x
    have hx1 : ‖x.1‖ < 1 := mem_unitDisc_iff.mp x.2
    let r : ℝ := (‖x.1‖ + 1) / 2
    have hxr : ‖x.1‖ < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hr0 : 0 ≤ r := (norm_nonneg x.1).trans hxr.le
    have hvr : 0 < v r := IsDiscWeight.pos r ⟨hr0, hr1⟩
    let δ : ℝ := (1 - ‖x.1‖) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hball : ball x.1 δ ⊆ closedBall (0 : ℂ) r := fun w hw ↦ by
      rw [mem_closedBall_zero_iff]
      have hwx : dist w x.1 < δ := mem_ball.mp hw
      have htri : ‖w‖ ≤ ‖w - x.1‖ + ‖x.1‖ := by simpa using norm_add_le (w - x.1) x.1
      rw [dist_eq_norm] at hwx
      dsimp [r, δ] at hwx ⊢
      linarith
    let C : ℝ := 2 * (max R 0 / v r) / δ
    refine equicontinuousAt_of_continuity_modulus (fun z : unitDisc ↦ C * dist z x) ?_ _ ?_
    · have hc : Continuous fun z : unitDisc ↦ C * dist z x := by fun_prop
      simpa using hc.tendsto x
    · filter_upwards [ball_mem_nhds x hδ] with z hz f
      have hf : ‖f.1‖ ≤ R := mem_closedBall_zero_iff.mp f.2
      have hdist := dist_toFunC_le_of_ball_subset v hf hδ hr1 hball hz
      change dist ((φ f) x) ((φ f) z) ≤ C * dist z x
      rw [dist_comm]
      change dist (f.1.toHolomorphic.val z) (f.1.toHolomorphic.val x) ≤ C * dist z x
      rw [← toFunC_apply_coe, ← toFunC_apply_coe]
      exact hdist
  have hφ_pt : ∀ x : unitDisc, ∃ Q : Set ℂ, IsCompact Q ∧ ∀ f : S, φ f x ∈ Q := by
    intro x
    have hx1 : ‖x.1‖ < 1 := mem_unitDisc_iff.mp x.2
    have hvx : 0 < v ‖x.1‖ := IsDiscWeight.pos ‖x.1‖ ⟨norm_nonneg x.1, hx1⟩
    let M : ℝ := max R 0 / v ‖x.1‖
    refine ⟨closedBall (0 : ℂ) M, isCompact_closedBall 0 M, fun f ↦ ?_⟩
    rw [mem_closedBall_zero_iff]
    change ‖f.1.toHolomorphic.val x‖ ≤ M
    rw [← toFunC_apply_coe]
    have hle := WeightedHolomorphicInfty.norm_toFunC_le_div_of_norm_le f.1 (norm_nonneg x.1) hx1
      le_rfl
    have hf : ‖f.1‖ ≤ R := mem_closedBall_zero_iff.mp f.2
    exact hle.trans (div_le_div_of_nonneg_right (hf.trans (le_max_left _ _)) hvx.le)
  have hC_comp : IsCompact (closure (Set.range φ)) :=
    _root_.ArzelaAscoli.isCompact_closure_range_of_equicontinuous hφ_eq hφ_pt
  have hpre : IsCompact (((↑) : HolomorphicOnDisc → C(unitDisc, ℂ)) ⁻¹' closure (Set.range φ)) :=
    (TauCeti.isClosed_holomorphicFunctions unitDisc).isClosedEmbedding_subtypeVal.isCompact_preimage
      hC_comp
  have himg_sub : WeightedHolomorphicInfty.toHolomorphicCLM v '' S ⊆
      ((↑) : HolomorphicOnDisc → C(unitDisc, ℂ)) ⁻¹' closure (Set.range φ) := by
    rintro _ ⟨f, hf, rfl⟩
    exact subset_closure ⟨⟨f, hf⟩, rfl⟩
  have hcl_isClosed : IsClosed (((↑) : HolomorphicOnDisc → C(unitDisc, ℂ)) ⁻¹'
      closure (Set.range φ)) :=
    isClosed_closure.preimage continuous_subtype_val
  exact hpre.of_isClosed_subset isClosed_closure (closure_minimal himg_sub hcl_isClosed)

/-- Membership in $H_w^0$ for any $f \in H_v^\infty$ when $\lim_{r \to 1^-} w(r)/v(r) = 0$. -/
theorem memWeightedZero_of_memWeightedInfty_of_tendsto_div (v w : ℝ → ℝ)
    [IsDiscWeight v] [IsDiscWeight w]
    (hvw : Tendsto (fun r : ℝ ↦ w r / v r) (nhdsWithin 1 (Iio 1)) (𝓝 0))
    (f : WeightedHolomorphicInfty v) : MemWeightedZero w f.toHolomorphic := by
  rw [memWeightedZero_iff_tendsto_maxModulus]
  have hbound : ∀ r ∈ Iio (1 : ℝ), 0 ≤ r →
      w r * maxModulus f.toHolomorphic r ≤ (w r / v r) * ‖f‖ := by
    intro r hr1 hr0
    have hvr : 0 < v r := IsDiscWeight.pos r ⟨hr0, hr1⟩
    have hwr : 0 ≤ w r := (IsDiscWeight.pos r ⟨hr0, hr1⟩).le
    have hmax : maxModulus f.toHolomorphic r ≤ ‖f‖ / v r :=
      (maxModulus_le_iff f.toHolomorphic hr0 hr1).mpr fun z hz ↦
        WeightedHolomorphicInfty.norm_toFunC_le_div_of_norm_le f hr0 hr1 (hz ▸ le_rfl)
    calc w r * maxModulus f.toHolomorphic r ≤ w r * (‖f‖ / v r) :=
          mul_le_mul_of_nonneg_left hmax hwr
      _ = (w r / v r) * ‖f‖ := by ring
  have hlim : Tendsto (fun r : ℝ ↦ (w r / v r) * ‖f‖) (nhdsWithin 1 (Iio 1)) (𝓝 0) := by
    simpa using hvw.mul_const ‖f‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
    exact mul_nonneg (IsDiscWeight.pos r ⟨hr.1.le, hr.2⟩).le
      (maxModulus_nonneg _ hr.1.le hr.2)
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
    exact hbound r hr.2 hr.1.le

/-- Canonical linking inclusion $H_v^\infty \hookrightarrow H_w^0$ when
$\lim_{r \to 1^-} w(r)/v(r) = 0$. -/
noncomputable def weightedLinkingZeroCLM (v w : ℝ → ℝ) [IsDiscWeight v] [IsDiscWeight w]
    (hvw : Tendsto (fun r : ℝ ↦ w r / v r) (nhdsWithin 1 (Iio 1)) (𝓝 0)) :
    WeightedHolomorphicInfty v →L[ℂ] WeightedHolomorphicZero w :=
  let hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Ico (0 : ℝ) 1, w r / v r ≤ C := by
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hvw 1 one_pos
    let r₀ : ℝ := max 0 (1 - δ / 2)
    have hr₀0 : 0 ≤ r₀ := le_max_left _ _
    have hr₀1 : r₀ < 1 := max_lt one_pos (by linarith)
    have hcont : ContinuousOn (fun r : ℝ ↦ w r / v r) (Icc 0 r₀) :=
      (IsDiscWeight.continuousOn.mono (Icc_subset_Ico_right hr₀1)).div
        (IsDiscWeight.continuousOn.mono (Icc_subset_Ico_right hr₀1))
        fun r hr ↦ (IsDiscWeight.pos r (Icc_subset_Ico_right hr₀1 hr)).ne'
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
    refine ⟨max M 1, by positivity, fun r hr ↦ ?_⟩
    by_cases hle : r ≤ r₀
    · exact (hM ⟨r, ⟨hr.1, hle⟩, rfl⟩).trans (le_max_left _ _)
    · have hr_gt : r₀ < r := not_le.mp hle
      have hdist : dist r 1 < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
        linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
      have hlt := hδ_lt hr.2 hdist
      have hnn : 0 ≤ w r / v r := div_nonneg (IsDiscWeight.pos r hr).le (IsDiscWeight.pos r hr).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt
      exact hlt.le.trans (le_max_right _ _)
  let C : ℝ := Classical.choose hbdd
  have hC0 : 0 ≤ C := (Classical.choose_spec hbdd).1
  have hC_le : ∀ r ∈ Ico (0 : ℝ) 1, w r / v r ≤ C := (Classical.choose_spec hbdd).2
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨⟨f.toHolomorphic,
          (memWeightedZero_of_memWeightedInfty_of_tendsto_div v w hvw f).memWeightedInfty⟩,
          (mem_weightedZeroSubmodule_iff w).mpr
            (memWeightedZero_of_memWeightedInfty_of_tendsto_div v w hvw f)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    C fun f ↦ by
      change ‖(⟨f.toHolomorphic, _⟩ : WeightedHolomorphicInfty w)‖ ≤ C * ‖f‖
      refine WeightedHolomorphicInfty.norm_le_iff.mpr fun z hz ↦ ?_
      have hzr : ‖z‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg z, hz⟩
      have hvz : 0 < v ‖z‖ := IsDiscWeight.pos ‖z‖ hzr
      have h1 := WeightedHolomorphicInfty.radialWeight_mul_norm_le_norm f hz
      calc w ‖z‖ * ‖toFunC f.toHolomorphic z‖
          = (w ‖z‖ / v ‖z‖) * (v ‖z‖ * ‖toFunC f.toHolomorphic z‖) := by
            field_simp [hvz.ne']
        _ ≤ C * ‖f‖ := mul_le_mul (hC_le ‖z‖ hzr) h1
            (mul_nonneg hvz.le (norm_nonneg _)) hC0

/-- Evaluation of `weightedLinkingZeroCLM`. -/
@[simp, grind =]
theorem weightedLinkingZeroCLM_apply_toHolomorphic (v w : ℝ → ℝ) [IsDiscWeight v] [IsDiscWeight w]
    (hvw : Tendsto (fun r : ℝ ↦ w r / v r) (nhdsWithin 1 (Iio 1)) (𝓝 0))
    (f : WeightedHolomorphicInfty v) :
    (weightedLinkingZeroCLM v w hvw f : WeightedHolomorphicInfty w).toHolomorphic =
      f.toHolomorphic := rfl

/-- `weightedLinkingZeroCLM` is injective. -/
theorem weightedLinkingZeroCLM_injective (v w : ℝ → ℝ) [IsDiscWeight v] [IsDiscWeight w]
    (hvw : Tendsto (fun r : ℝ ↦ w r / v r) (nhdsWithin 1 (Iio 1)) (𝓝 0)) :
    Function.Injective (weightedLinkingZeroCLM v w hvw) :=
  fun _ _ h ↦ WeightedHolomorphicInfty.ext
    (congrArg (fun x : WeightedHolomorphicZero w ↦ x.1.toHolomorphic) h)

/-- Canonical linking inclusion $H_v^\infty \hookrightarrow H_w^\infty$ when
$\lim_{r \to 1^-} w(r)/v(r) = 0$. -/
noncomputable def weightedLinkingCLM (v w : ℝ → ℝ) [IsDiscWeight v] [IsDiscWeight w]
    (hvw : Tendsto (fun r : ℝ ↦ w r / v r) (nhdsWithin 1 (Iio 1)) (𝓝 0)) :
    WeightedHolomorphicInfty v →L[ℂ] WeightedHolomorphicInfty w :=
  (weightedZeroSubmodule w).subtypeL.comp (weightedLinkingZeroCLM v w hvw)

/-- Evaluation of `weightedLinkingCLM`. -/
@[simp, grind =]
theorem weightedLinkingCLM_apply_toHolomorphic (v w : ℝ → ℝ) [IsDiscWeight v] [IsDiscWeight w]
    (hvw : Tendsto (fun r : ℝ ↦ w r / v r) (nhdsWithin 1 (Iio 1)) (𝓝 0))
    (f : WeightedHolomorphicInfty v) :
    (weightedLinkingCLM v w hvw f).toHolomorphic = f.toHolomorphic := rfl

/-- `weightedLinkingCLM` is injective. -/
theorem weightedLinkingCLM_injective (v w : ℝ → ℝ) [IsDiscWeight v] [IsDiscWeight w]
    (hvw : Tendsto (fun r : ℝ ↦ w r / v r) (nhdsWithin 1 (Iio 1)) (𝓝 0)) :
    Function.Injective (weightedLinkingCLM v w hvw) :=
  fun _ _ h ↦ WeightedHolomorphicInfty.ext
    (congrArg (fun g : WeightedHolomorphicInfty w ↦ g.toHolomorphic) h)

/-- Helper estimate for `seqCompact_weightedLinkingZeroCLM`: bounding `‖T f - T g‖` by compact
supremum on `‖z‖ ≤ r` plus weight-ratio bound on `r < ‖z‖ < 1`. -/
private lemma norm_weightedLinkingZeroCLM_sub_le (v w : ℝ → ℝ) [IsDiscWeight v] [IsDiscWeight w]
    (hvw : Tendsto (fun r : ℝ ↦ w r / v r) (nhdsWithin 1 (Iio 1)) (𝓝 0))
    {f g : WeightedHolomorphicInfty v} (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    {r c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hin : ∀ z : ℂ, ‖z‖ < 1 → ‖z‖ ≤ r → ‖toFunC f.toHolomorphic z - toFunC g.toHolomorphic z‖ ≤ c₁)
    (hout : ∀ z : ℂ, ‖z‖ < 1 → r < ‖z‖ → w ‖z‖ / v ‖z‖ ≤ c₂) :
    ‖weightedLinkingZeroCLM v w hvw f - weightedLinkingZeroCLM v w hvw g‖ ≤
      max (w 0 * c₁) (c₂ * 2) := by
  change ‖((weightedLinkingZeroCLM v w hvw f - weightedLinkingZeroCLM v w hvw g :
    WeightedHolomorphicZero w) : WeightedHolomorphicInfty w)‖ ≤ max (w 0 * c₁) (c₂ * 2)
  refine WeightedHolomorphicInfty.norm_le_iff.mpr fun z hz ↦ ?_
  have hsub : ((weightedLinkingZeroCLM v w hvw f - weightedLinkingZeroCLM v w hvw g :
      WeightedHolomorphicZero w) : WeightedHolomorphicInfty w).toHolomorphic =
      f.toHolomorphic - g.toHolomorphic := rfl
  rw [hsub, toFunC_sub]
  by_cases hzr : ‖z‖ ≤ r
  · refine le_max_of_le_left ?_
    have hw0 : 0 ≤ w 0 := (IsDiscWeight.pos 0 ⟨le_rfl, one_pos⟩).le
    have hwz : w ‖z‖ ≤ w 0 := IsDiscWeight.antitoneOn ⟨le_rfl, one_pos⟩
      ⟨norm_nonneg z, hz⟩ (norm_nonneg z)
    exact mul_le_mul hwz (hin z hz hzr) (norm_nonneg _) hw0
  · refine le_max_of_le_right ?_
    have hzr_gt : r < ‖z‖ := not_le.mp hzr
    have hzr_mem : ‖z‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg z, hz⟩
    have hvz : 0 < v ‖z‖ := IsDiscWeight.pos ‖z‖ hzr_mem
    have hwz : 0 ≤ w ‖z‖ := (IsDiscWeight.pos ‖z‖ hzr_mem).le
    have hf1 : v ‖z‖ * ‖toFunC f.toHolomorphic z‖ ≤ 1 :=
      (WeightedHolomorphicInfty.radialWeight_mul_norm_le_norm f hz).trans hf
    have hg1 : v ‖z‖ * ‖toFunC g.toHolomorphic z‖ ≤ 1 :=
      (WeightedHolomorphicInfty.radialWeight_mul_norm_le_norm g hz).trans hg
    have htri : ‖toFunC f.toHolomorphic z - toFunC g.toHolomorphic z‖ ≤
        ‖toFunC f.toHolomorphic z‖ + ‖toFunC g.toHolomorphic z‖ := norm_sub_le _ _
    calc w ‖z‖ * ‖toFunC f.toHolomorphic z - toFunC g.toHolomorphic z‖
        = (w ‖z‖ / v ‖z‖) * (v ‖z‖ *
            ‖toFunC f.toHolomorphic z - toFunC g.toHolomorphic z‖) := by
          field_simp [hvz.ne']
      _ ≤ (w ‖z‖ / v ‖z‖) * (v ‖z‖ * ‖toFunC f.toHolomorphic z‖ +
            v ‖z‖ * ‖toFunC g.toHolomorphic z‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hwz hvz.le)
          rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri hvz.le
      _ ≤ c₂ * (1 + 1) := mul_le_mul (hout z hz hzr_gt) (add_le_add hf1 hg1)
          (add_nonneg (mul_nonneg hvz.le (norm_nonneg _)) (mul_nonneg hvz.le (norm_nonneg _))) hc₂
      _ = c₂ * 2 := by ring

/-- Helper lemma: any sequence in the closed unit ball of $H_v^\infty$ has a subsequence
converging in $H_w^0$ when $\lim_{r \to 1^-} w(r)/v(r) = 0$. -/
private lemma seqCompact_weightedLinkingZeroCLM (v w : ℝ → ℝ) [IsDiscWeight v] [IsDiscWeight w]
    (hvw : Tendsto (fun r : ℝ ↦ w r / v r) (nhdsWithin 1 (Iio 1)) (𝓝 0))
    (u : ℕ → WeightedHolomorphicInfty v) (hu : ∀ n, ‖u n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : WeightedHolomorphicZero w,
      Tendsto (fun k ↦ weightedLinkingZeroCLM v w hvw (u (φ k))) atTop (𝓝 g) := by
  let _ : LocallyCompactSpace unitDisc := unitDisc.isOpen.locallyCompactSpace
  let T := weightedLinkingZeroCLM v w hvw
  let K : Set HolomorphicOnDisc :=
    closure (WeightedHolomorphicInfty.toHolomorphicCLM v ''
      Metric.closedBall (0 : WeightedHolomorphicInfty v) 1)
  have hK_comp : IsCompact K := isCompact_closure_image_toHolomorphic v 1
  have hu_mem : ∀ n : ℕ, (u n).toHolomorphic ∈ K := fun n ↦
    subset_closure ⟨u n, mem_closedBall_zero_iff.mpr (hu n), rfl⟩
  have : FirstCountableTopology HolomorphicOnDisc :=
    (isFrechetSpace_holomorphicOnDisc).firstCountableTopology
  obtain ⟨g₀, _, φ, hφ_mono, hφ_lim⟩ := hK_comp.isSeqCompact hu_mem
  have hT_cauchy : CauchySeq (fun k ↦ T (u (φ k))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hvw (ε / 4) (by positivity)
    let r : ℝ := max 0 (1 - δ / 2)
    have hr1 : r < 1 := max_lt one_pos (by linarith)
    have hw0 : 0 < w 0 := IsDiscWeight.pos 0 ⟨le_rfl, one_pos⟩
    let K_disc : Set unitDisc := Subtype.val ⁻¹' closedBall (0 : ℂ) r
    have hK_disc_comp : IsCompact K_disc :=
      (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr (by
        have him : Subtype.val '' K_disc = closedBall (0 : ℂ) r := by
          ext z
          simp only [mem_image, mem_preimage, K_disc, mem_closedBall_zero_iff]
          exact ⟨fun ⟨w, hw, hzw⟩ ↦ hzw ▸ hw, fun hz ↦
            ⟨⟨z, mem_unitDisc_iff.mpr (hz.trans_lt hr1)⟩, hz, rfl⟩⟩
        rw [him]
        exact isCompact_closedBall 0 r)
    have h_lim_unif : TendstoUniformlyOn
        (fun k (z : unitDisc) ↦ (u (φ k)).toHolomorphic.val z) g₀.val atTop K_disc := by
      have h_lim_C : Tendsto (fun k ↦ ((u (φ k)).toHolomorphic : C(unitDisc, ℂ))) atTop
          (𝓝 (g₀ : C(unitDisc, ℂ))) :=
        continuous_subtype_val.tendsto g₀ |>.comp hφ_lim
      rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly,
        tendstoLocallyUniformly_iff_forall_isCompact] at h_lim_C
      exact h_lim_C K_disc hK_disc_comp
    rw [Metric.tendstoUniformlyOn_iff] at h_lim_unif
    obtain ⟨N, hN⟩ := (h_lim_unif (ε / (2 * (w 0 + 1)))
      (div_pos hε (by positivity))).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hbd := norm_weightedLinkingZeroCLM_sub_le v w hvw (hu (φ m)) (hu (φ n)) (r := r)
      (c₁ := ε / (w 0 + 1)) (c₂ := ε / 4) (by positivity)
      (fun z hz hzr ↦ by
        let w₀ : unitDisc := ⟨z, mem_unitDisc_iff.mpr hz⟩
        have hw₀_mem : w₀ ∈ K_disc := mem_closedBall_zero_iff.mpr hzr
        have hdm := hN m hm w₀ hw₀_mem
        have hdn := hN n hn w₀ hw₀_mem
        have htri := (dist_triangle ((u (φ m)).toHolomorphic.val w₀) (g₀.val w₀)
          ((u (φ n)).toHolomorphic.val w₀)).trans_lt (by
            rw [dist_comm (g₀.val w₀) ((u (φ m)).toHolomorphic.val w₀)] at hdm
            calc dist ((u (φ m)).toHolomorphic.val w₀) (g₀.val w₀) +
                  dist (g₀.val w₀) ((u (φ n)).toHolomorphic.val w₀)
                < ε / (2 * (w 0 + 1)) + ε / (2 * (w 0 + 1)) := add_lt_add hdm hdn
              _ = ε / (w 0 + 1) := by field_simp; ring)
        rw [dist_eq_norm, ← toFunC_apply_coe, ← toFunC_apply_coe] at htri
        exact htri.le)
      (fun z hz hzr_gt ↦ by
        have hdist1 : dist ‖z‖ 1 < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz), neg_sub]
          linarith [le_max_right (0 : ℝ) (1 - δ / 2)]
        have hratio := hδ_lt hz hdist1
        have hzr_mem : ‖z‖ ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg z, hz⟩
        have hvz : 0 < v ‖z‖ := IsDiscWeight.pos ‖z‖ hzr_mem
        have hwz : 0 ≤ w ‖z‖ := (IsDiscWeight.pos ‖z‖ hzr_mem).le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hwz hvz.le)] at hratio
        exact hratio.le)
    have hlt_max : max (w 0 * (ε / (w 0 + 1))) (ε / 4 * 2) < ε := by
      refine max_lt ?_ (by linarith)
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [hw0, hε]
    exact hbd.trans_lt hlt_max
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hT_cauchy
  exact ⟨φ, hφ_mono, g, hg⟩

private lemma isCompactOperator_of_seqCompact_ball {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] F)
    (hseq : ∀ u : ℕ → E, (∀ n, ‖u n‖ ≤ 1) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : F, Tendsto (fun k ↦ T (u (φ k))) atTop (𝓝 g)) :
    IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (T : E →ₗ[ℂ] F)
    zero_lt_one).mpr ?_
  rw [isCompact_iff_isSeqCompact]
  intro x hx
  have hx' : ∀ n : ℕ, ∃ y ∈ T '' Metric.closedBall (0 : E) 1,
      dist (x n) y < 1 / ((n : ℝ) + 1) := fun n ↦
    Metric.mem_closure_iff.mp (hx n) (1 / ((n : ℝ) + 1)) (by positivity)
  choose y hy_ball hy_dist using hx'
  choose u hu_mem hu_eq using hy_ball
  obtain ⟨φ, hφ_mono, g, hg⟩ := hseq u fun n ↦ mem_closedBall_zero_iff.mp (hu_mem n)
  have hlim_x : Tendsto (fun k : ℕ ↦ x (φ k)) atTop (𝓝 g) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hk
    have hk₂ : K₂ ≤ k := (le_max_right _ _).trans hk
    have h1 : dist (x (φ k)) (T (u (φ k))) < 1 / ((φ k : ℝ) + 1) := by
      rw [hu_eq (φ k)]
      exact hy_dist (φ k)
    have h2 : (1 : ℝ) / ((φ k : ℝ) + 1) < ε / 2 := by
      have hpos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2), one_mul]
      have h_phi : (k : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr (hφ_mono.id_le k)
      have hK₂_le : (K₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk₂
      have h_mul : 2 < (K₂ : ℝ) * ε := (div_lt_iff₀ hε).mp hK₂
      have h_le : (K₂ : ℝ) * ε ≤ ((φ k : ℝ) + 1) * ε :=
        mul_le_mul_of_nonneg_right (hK₂_le.trans (h_phi.trans (le_add_of_nonneg_right one_pos.le)))
          hε.le
      rw [mul_comm ε _]
      exact h_mul.trans_le h_le
    have h3 : dist (T (u (φ k))) g < ε / 2 := hK₁ k hk₁
    calc dist (x (φ k)) g ≤ dist (x (φ k)) (T (u (φ k))) + dist (T (u (φ k))) g :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (h1.trans h2) h3
      _ = ε := add_halves ε
  exact ⟨g, isClosed_closure.mem_of_tendsto hlim_x (Eventually.of_forall fun k ↦ hx (φ k)),
    φ, hφ_mono, hlim_x⟩

/-- Compactness of the linking inclusion $H_v^\infty \hookrightarrow H_w^0$ when
$\lim_{r \to 1^-} w(r)/v(r) = 0$. -/
theorem isCompactOperator_weightedLinkingZeroCLM (v w : ℝ → ℝ) [IsDiscWeight v] [IsDiscWeight w]
    (hvw : Tendsto (fun r : ℝ ↦ w r / v r) (nhdsWithin 1 (Iio 1)) (𝓝 0)) :
    IsCompactOperator (weightedLinkingZeroCLM v w hvw) :=
  isCompactOperator_of_seqCompact_ball (weightedLinkingZeroCLM v w hvw)
    (seqCompact_weightedLinkingZeroCLM v w hvw)

/-- Compactness of the linking inclusion $H_v^\infty \hookrightarrow H_w^\infty$ when
$\lim_{r \to 1^-} w(r)/v(r) = 0$. -/
theorem isCompactOperator_weightedLinkingCLM (v w : ℝ → ℝ) [IsDiscWeight v] [IsDiscWeight w]
    (hvw : Tendsto (fun r : ℝ ↦ w r / v r) (nhdsWithin 1 (Iio 1)) (𝓝 0)) :
    IsCompactOperator (weightedLinkingCLM v w hvw) :=
  (isCompactOperator_weightedLinkingZeroCLM v w hvw).clm_comp (weightedZeroSubmodule w).subtypeL

end WeightedBanachSpaces

end Papers.arxiv_2409_11371

