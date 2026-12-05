module

/- Source paper attribution (adapted work):
   Compatibility layer restoring `NValuedDynamics`, `NValuedGroupAction`, and left-multiplication
   growth definitions for Mikhail Kornev, "$n$-valued Coset Groups and Dynamics",
   arXiv:2401.12718v1, against `PaperLib` `728bd41ffa3f`.
-/

public import PaperLib.GroupTheory.SpecificGroups.NValuedGroup.Basic
public import PaperLib.GroupTheory.SpecificGroups.NValuedGroup.CosetGroup
public import PaperLib.GroupTheory.SpecificGroups.NValuedGroup.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Local Compatibility Layer for $n$-Valued Dynamics, Actions, and Growth (`arxiv-2401.12718`)

Restores the `NValuedDynamics`, `NValuedGroupAction`, `leftMulDynamics`, `leftMulGrowthFinset`,
`leftMulGrowth`, `HasPolynomialGrowth`, `HasExponentialGrowth`, and `Sym` bind aliases used by
`Papers.arxiv_2401_12718.*` after upstream refactoring of `PaperLib`.
-/

public section

namespace Sym

export PaperLib.Sym (join bind coe_bind mem_bind bind_def bind_congr bind_nil bind_cons
  bind_oneEquiv bind_oneEquiv_right bind_assoc bind_cast_left bind_cast_right bind_comm
  map_bind bind_map map_cast cast_replicate eq_oneEquiv_of_mem oneEquiv_symm_eq_of_mem)

end Sym

namespace PaperLib.Group

open scoped PaperLib.Sym

/-- An `n`-valued dynamical system on a state space `X`, given by a step map `X → Sym X n`. -/
structure NValuedDynamics (X : Type*) (n : ℕ) where
  /-- Single-step multivalued transition map `X → Sym X n`. -/
  step : X → Sym X n

namespace NValuedDynamics

/-- Coercion of an `n`-valued dynamical system to its step function `X → Sym X n`. -/
instance instCoeFun {X : Type*} {n : ℕ} : CoeFun (NValuedDynamics X n) (fun _ ↦ X → Sym X n) :=
  ⟨NValuedDynamics.step⟩

/-- The `k`-th iterate of an `n`-valued dynamical system `T` starting at `x`. -/
@[expose]
def iter {X : Type*} {n : ℕ} (T : NValuedDynamics X n) (x : X) : (k : ℕ) → Sym X (n ^ k)
  | 0 => Sym.cast (Nat.pow_zero n).symm (Sym.oneEquiv x)
  | k + 1 => Sym.cast (Nat.pow_succ n k).symm (PaperLib.Sym.bind (T.iter x k) T.step)

/-- Base case `k = 0` of `NValuedDynamics.iter`. -/
theorem iter_zero {X : Type*} {n : ℕ} (T : NValuedDynamics X n) (x : X) :
    T.iter x 0 = Sym.cast (Nat.pow_zero n).symm (Sym.oneEquiv x) :=
  rfl

/-- Inductive step `k + 1` of `NValuedDynamics.iter`. -/
theorem iter_succ {X : Type*} {n : ℕ} (T : NValuedDynamics X n) (x : X) (k : ℕ) :
    T.iter x (k + 1) = Sym.cast (Nat.pow_succ n k).symm (PaperLib.Sym.bind (T.iter x k) T.step) :=
  rfl

/-- A growth sequence `f : ℕ → ℕ` has polynomial growth if it is bounded by `C * (k + 1) ^ d`. -/
def HasPolynomialGrowth (f : ℕ → ℕ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k : ℕ, (f k : ℝ) ≤ C * ((k : ℝ) + 1) ^ d

/-- Unfolding characterization of `HasPolynomialGrowth`. -/
theorem hasPolynomialGrowth_iff (f : ℕ → ℕ) :
    HasPolynomialGrowth f ↔
      ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ k : ℕ, (f k : ℝ) ≤ C * ((k : ℝ) + 1) ^ d := by
  rfl

/-- A growth sequence `f : ℕ → ℕ` has exponential growth if `c * r ^ k ≤ f k` eventually for some
`r > 1` and `c > 0`. -/
def HasExponentialGrowth (f : ℕ → ℕ) : Prop :=
  ∃ r : ℝ, 1 < r ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → c * r ^ k ≤ (f k : ℝ)

/-- Unfolding characterization of `HasExponentialGrowth`. -/
theorem hasExponentialGrowth_iff (f : ℕ → ℕ) :
    HasExponentialGrowth f ↔
      ∃ r : ℝ, 1 < r ∧ ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ k : ℕ, N ≤ k → c * r ^ k ≤ (f k : ℝ) := by
  rfl

/-- The linear sequence `k ↦ k + 1` has polynomial growth. -/
theorem hasPolynomialGrowth_linear : HasPolynomialGrowth (fun k ↦ k + 1) := by
  refine ⟨1, 1, by norm_num, fun k ↦ ?_⟩
  simp

/-- The exponential sequence `k ↦ 2 ^ k` has exponential growth. -/
theorem hasExponentialGrowth_two_pow : HasExponentialGrowth (fun k ↦ 2 ^ k) := by
  refine ⟨2, by norm_num, 1, by norm_num, 0, fun k _ ↦ ?_⟩
  simp

/-- Exponential growth precludes polynomial growth. -/
theorem HasExponentialGrowth.not_hasPolynomialGrowth {f : ℕ → ℕ} (hexp : HasExponentialGrowth f) :
    ¬ HasPolynomialGrowth f := by
  rintro ⟨d, C, hC, hpoly⟩
  rcases hexp with ⟨r, hr, c, hc, N, hN⟩
  have hr_pos : 0 < r := zero_lt_one.trans hr
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · have h1 := hN N le_rfl
    have h2 := hpoly N
    have hpos : 0 < c * r ^ N := mul_pos hc (pow_pos hr_pos N)
    linarith
  · have htend0 :
        Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) ^ d) / r ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt d hr
    have htend1 :
        Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ d / r ^ (k + 1)) Filter.atTop (nhds 0) :=
      htend0.comp (Filter.tendsto_add_atTop_nat 1)
    have htend2 :
        Filter.Tendsto (fun k : ℕ ↦ r * (((k + 1 : ℕ) : ℝ) ^ d / r ^ (k + 1)))
          Filter.atTop (nhds 0) := by
      simpa using htend1.const_mul r
    have hlt : ∀ᶠ k : ℕ in Filter.atTop,
        r * (((k + 1 : ℕ) : ℝ) ^ d / r ^ (k + 1)) < c / C :=
      htend2.eventually (gt_mem_nhds (div_pos hc hC_pos))
    rw [Filter.eventually_atTop] at hlt
    rcases hlt with ⟨M, hM⟩
    let k := max N M
    have hkN : N ≤ k := le_max_left N M
    have hkM : M ≤ k := le_max_right N M
    have hlow : c * r ^ k ≤ (f k : ℝ) := hN k hkN
    have hhigh : (f k : ℝ) ≤ C * ((k : ℝ) + 1) ^ d := hpoly k
    have hbound : r * (((k + 1 : ℕ) : ℝ) ^ d / r ^ (k + 1)) < c / C := hM k hkM
    have hEq : r * (((k + 1 : ℕ) : ℝ) ^ d / r ^ (k + 1)) = ((k : ℝ) + 1) ^ d / r ^ k := by
      rw [Nat.cast_add, Nat.cast_one, pow_succ']
      field_simp [hr_pos.ne']
    rw [hEq] at hbound
    have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
    have h1 : c / C ≤ ((k : ℝ) + 1) ^ d / r ^ k := by
      rw [div_le_div_iff₀ hC_pos hrk_pos]
      nlinarith
    linarith

end NValuedDynamics

/-- Action of an `n`-valued group `G` on a set `Y`. -/
class NValuedGroupAction (G Y : Type*) (n : ℕ) [NValuedGroup G n] where
  /-- Multivalued scalar action `G → Y → Sym Y n`. -/
  nvSmul : G → Y → Sym Y n
  /-- Associativity of the `n`-valued action. -/
  nvMul_nvSmul : ∀ g₁ g₂ : G, ∀ y : Y,
    PaperLib.Sym.bind (nvSmul g₂ y) (nvSmul g₁) =
      PaperLib.Sym.bind (NValuedGroup.nvMul (n := n) g₁ g₂) (fun g ↦ nvSmul g y)
  /-- Unit law of the `n`-valued action. -/
  one_nvSmul : ∀ y : Y, nvSmul (NValuedGroup.one n) y = Sym.replicate n y

namespace NValuedGroupAction

/-- Iterated action of `g : G` on `y : Y` after `k` steps. -/
@[expose]
def actionIter {G Y : Type*} {n : ℕ} [NValuedGroup G n] [NValuedGroupAction G Y n]
    (g : G) (y : Y) : (k : ℕ) → Sym Y (n ^ k)
  | 0 => Sym.cast (Nat.pow_zero n).symm (Sym.oneEquiv y)
  | k + 1 =>
    Sym.cast (Nat.pow_succ n k).symm (PaperLib.Sym.bind (actionIter g y k) (nvSmul g))

/-- Base case `k = 0` of `NValuedGroupAction.actionIter`. -/
theorem actionIter_zero {G Y : Type*} {n : ℕ} [NValuedGroup G n] [NValuedGroupAction G Y n]
    (g : G) (y : Y) :
    actionIter (G := G) (Y := Y) (n := n) g y 0 =
      Sym.cast (Nat.pow_zero n).symm (Sym.oneEquiv y) :=
  rfl

/-- Inductive step `k + 1` of `NValuedGroupAction.actionIter`. -/
theorem actionIter_succ {G Y : Type*} {n : ℕ} [NValuedGroup G n] [NValuedGroupAction G Y n]
    (g : G) (y : Y) (k : ℕ) :
    actionIter (G := G) (Y := Y) (n := n) g y (k + 1) =
      Sym.cast (Nat.pow_succ n k).symm
        (PaperLib.Sym.bind (actionIter (G := G) (Y := Y) (n := n) g y k) (nvSmul g)) :=
  rfl

end NValuedGroupAction

namespace NValuedGroup

/-- Canonical left regular action of an `n`-valued group `G` on itself. -/
instance selfAction (G : Type*) (n : ℕ) [NValuedGroup G n] : NValuedGroupAction G G n where
  nvSmul g x := nvMul (n := n) g x
  nvMul_nvSmul g₁ g₂ x := nvMul_assoc (n := n) g₁ g₂ x
  one_nvSmul x := one_nvMul (n := n) x

/-- Left-multiplication `n`-valued dynamical system generated by `g : X`. -/
@[expose]
def leftMulDynamics {X : Type*} {n : ℕ} [NValuedGroup X n] (g : X) : NValuedDynamics X n where
  step x := nvMul (n := n) g x

/-- The finite set of all elements reachable within `k` steps of `nvPow g`. -/
noncomputable def leftMulGrowthFinset {X : Type*} {n : ℕ} [NValuedGroup X n]
    (g : X) (k : ℕ) : Finset X := by
  classical
  exact (Finset.range (k + 1)).biUnion fun i ↦ (nvPow (n := n) g i : Multiset X).toFinset

/-- Membership characterization for `leftMulGrowthFinset`. -/
theorem mem_leftMulGrowthFinset {X : Type*} {n : ℕ} [NValuedGroup X n]
    {g z : X} {k : ℕ} :
    z ∈ leftMulGrowthFinset (n := n) g k ↔ ∃ i ≤ k, z ∈ nvPow (n := n) g i := by
  classical
  simp only [leftMulGrowthFinset, Finset.mem_biUnion, Finset.mem_range, Multiset.mem_toFinset,
    Sym.mem_coe, Nat.lt_succ_iff]

/-- The growth function `ξ_k(g) = |⋃_{i ≤ k} g^i|` of an `n`-valued group at `g`. -/
@[expose]
noncomputable def leftMulGrowth {X : Type*} {n : ℕ} [NValuedGroup X n]
    (g : X) (k : ℕ) : ℕ :=
  (leftMulGrowthFinset (n := n) g k).card

/-- Injective homomorphisms preserve `leftMulGrowth`. -/
theorem leftMulGrowth_map_of_injective {X Y : Type*} {n : ℕ}
    [NValuedGroup X n] [NValuedGroup Y n] (f : NValuedGroupHom X Y n)
    (hf : Function.Injective f) (g : X) (k : ℕ) :
    leftMulGrowth (n := n) (f g) k = leftMulGrowth (n := n) g k := by
  classical
  have hImg : leftMulGrowthFinset (n := n) (f g) k =
      (leftMulGrowthFinset (n := n) g k).image f := by
    ext y
    rw [mem_leftMulGrowthFinset, Finset.mem_image]
    constructor
    · rintro ⟨i, hik, hy⟩
      rw [← map_nvPow f g i, Sym.mem_map] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact ⟨x, mem_leftMulGrowthFinset.2 ⟨i, hik, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases mem_leftMulGrowthFinset.1 hx with ⟨i, hik, hxi⟩
      exact ⟨i, hik, mem_nvPow_map f hxi⟩
  rw [leftMulGrowth, leftMulGrowth, hImg, Finset.card_image_of_injective _ hf]

private theorem le_of_mem_nvPow_one_natTwoValued :
    ∀ {k y : ℕ}, y ∈ @nvPow ℕ 2 natTwoValued 1 k → y ≤ k
  | 0, y, hy => by
    rw [@mem_nvPow_zero ℕ 2 natTwoValued 1 y] at hy
    subst hy
    exact le_rfl
  | k + 1, y, hy => by
    rw [@mem_nvPow_succ ℕ 2 natTwoValued 1 y k] at hy
    rcases hy with ⟨z, hz, hyz⟩
    have hzk : z ≤ k := le_of_mem_nvPow_one_natTwoValued hz
    rw [natTwoValued_nvMul] at hyz
    simp only [Sym.mem_cons, Sym.notMem_nil, or_false] at hyz
    rcases hyz with rfl | rfl <;> omega

/-- Linear growth of `natTwoValued` at generator `1`: `leftMulGrowth 1 k = k + 1`. -/
theorem natTwoValued_leftMulGrowth (k : ℕ) :
    @leftMulGrowth ℕ 2 natTwoValued 1 k = k + 1 := by
  have hEq : @leftMulGrowthFinset ℕ 2 natTwoValued 1 k = Finset.range (k + 1) := by
    ext y
    rw [@mem_leftMulGrowthFinset ℕ 2 natTwoValued, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨i, hik, hy⟩
      exact (le_of_mem_nvPow_one_natTwoValued hy).trans hik
    · intro hyk
      rcases Nat.eq_zero_or_pos y with rfl | hypos
      · exact ⟨0, Nat.zero_le k, (@mem_nvPow_zero ℕ 2 natTwoValued 1 0).2 rfl⟩
      · exact ⟨y, hyk, mem_nvPow_one_natTwoValued y hypos⟩
  change (@leftMulGrowthFinset ℕ 2 natTwoValued 1 k).card = k + 1
  rw [hEq, Finset.card_range]

end NValuedGroup

end PaperLib.Group
