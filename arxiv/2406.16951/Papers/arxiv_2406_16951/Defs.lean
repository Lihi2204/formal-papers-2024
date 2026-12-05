module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkat Murali, Sithembele Nkonkobe,
   "Extended Equivalence of Fuzzy Sets", arXiv:2406.16951 (v1),
   https://arxiv.org/abs/2406.16951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Logic.ManyValued.FuzzySet
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.UnitInterval

/-!
# Core Definitions for Extended Equivalence of Fuzzy Sets

Core definitions and basic API for Venkat Murali and Sithembele Nkonkobe,
*Extended Equivalence of Fuzzy Sets* (`arXiv:2406.16951v1`):
- Fuzzy subsets on canonical `FuzzySet.LFuzzySet unitInterval X`, weak/tight $\alpha$-cuts, image,
  kernel, core, and support (Sections 1–2).
- Classical equivalence relations on fuzzy sets: Volf's relation (`definition:1a`), Makamba's
  relation (`definition:1*`), and Murali's preferential equality (`definition:1`).
- Spike configurations $0 = a_0 < a_1 < \cdots < a_k < a_{k+1} = 1$, spike-avoiding fuzzy sets
  $I^X$ (`TightFuzzySet`), extended equivalence (`definition:*` / `definition:2`), and tight
  $\alpha$-cuts (Section 3).
- Flags, keychains, tight keychains, and pinned flags (Sections 1, 3, and 5).
- Equivalence-class quotient types $\mathcal{F}_{n,2}(k)$, $\mathcal{F}_{n,1}(k)$,
  $\mathcal{F}_{n,0}(k)$ and their closed-form Stirling–binomial counting formulas
  (`f₀Formula`, `f₀Formula_def`, `f₂Formula`, `f₂Formula_def`).
-/

public section

namespace Papers.arxiv_2406_16951

open unitInterval

section FuzzySetNotions

variable {X : Type*}

/-- The $\alpha$-cut `{x : X | α ≤ μ x}` of a fuzzy subset `μ : LFuzzySet unitInterval X`
(Section 1, p. 1). -/
@[expose] def alphaCut (μ : FuzzySet.LFuzzySet unitInterval X) (α : unitInterval) : Set X :=
  μ.weakCut α

lemma alphaCut_def (μ : FuzzySet.LFuzzySet unitInterval X) (α : unitInterval) :
    alphaCut μ α = {x : X | α ≤ μ x} := rfl

@[simp]
lemma mem_alphaCut_iff {μ : FuzzySet.LFuzzySet unitInterval X} {α : unitInterval} {x : X} :
    x ∈ alphaCut μ α ↔ α ≤ μ x := Iff.rfl

/-- The image `Im(μ) = {μ(x) ∈ [0, 1] : x ∈ X}` of a fuzzy subset `μ` (Section 2, p. 2). -/
@[expose] def fuzzyImage (μ : FuzzySet.LFuzzySet unitInterval X) : Set unitInterval :=
  Set.range μ

lemma fuzzyImage_def (μ : FuzzySet.LFuzzySet unitInterval X) :
    fuzzyImage μ = Set.range μ := rfl

@[simp]
lemma mem_fuzzyImage_iff {μ : FuzzySet.LFuzzySet unitInterval X} {α : unitInterval} :
    α ∈ fuzzyImage μ ↔ ∃ x : X, μ x = α := Iff.rfl

/-- The kernel block `{x : X | μ x = α}` associated to a membership degree `α`
(Section 2, p. 2). -/
@[expose] def fuzzyKernelBlock (μ : FuzzySet.LFuzzySet unitInterval X) (α : unitInterval) :
    Set X :=
  {x : X | μ x = α}

lemma fuzzyKernelBlock_def (μ : FuzzySet.LFuzzySet unitInterval X) (α : unitInterval) :
    fuzzyKernelBlock μ α = {x : X | μ x = α} := rfl

@[simp]
lemma mem_fuzzyKernelBlock_iff {μ : FuzzySet.LFuzzySet unitInterval X} {α : unitInterval} {x : X} :
    x ∈ fuzzyKernelBlock μ α ↔ μ x = α := Iff.rfl

/-- The kernel `ker(μ) = {X_α ⊆ X : α ∈ Im(μ)}` of a fuzzy subset `μ` (Section 2, p. 2). -/
@[expose] def fuzzyKernel (μ : FuzzySet.LFuzzySet unitInterval X) : Set (Set X) :=
  {S : Set X | ∃ α ∈ fuzzyImage μ, S = fuzzyKernelBlock μ α}

lemma fuzzyKernel_def (μ : FuzzySet.LFuzzySet unitInterval X) :
    fuzzyKernel μ = {S : Set X | ∃ α ∈ fuzzyImage μ, S = fuzzyKernelBlock μ α} := rfl

@[simp]
lemma mem_fuzzyKernel_iff {μ : FuzzySet.LFuzzySet unitInterval X} {S : Set X} :
    S ∈ fuzzyKernel μ ↔ ∃ α ∈ fuzzyImage μ, S = fuzzyKernelBlock μ α := Iff.rfl

/-- The core `core(μ) = {x ∈ X : μ(x) = 1}` of a fuzzy subset `μ` (Section 2, p. 2). -/
@[expose] def fuzzyCore (μ : FuzzySet.LFuzzySet unitInterval X) : Set X :=
  {x : X | μ x = 1}

lemma fuzzyCore_def (μ : FuzzySet.LFuzzySet unitInterval X) :
    fuzzyCore μ = {x : X | μ x = 1} := rfl

@[simp]
lemma mem_fuzzyCore_iff {μ : FuzzySet.LFuzzySet unitInterval X} {x : X} :
    x ∈ fuzzyCore μ ↔ μ x = 1 := Iff.rfl

/-- The support `supp(μ) = {x ∈ X : μ(x) > 0}` of a fuzzy subset `μ` (Section 2, p. 2). -/
@[expose] def fuzzySupport (μ : FuzzySet.LFuzzySet unitInterval X) : Set X :=
  {x : X | (0 : unitInterval) < μ x}

lemma fuzzySupport_def (μ : FuzzySet.LFuzzySet unitInterval X) :
    fuzzySupport μ = {x : X | (0 : unitInterval) < μ x} := rfl

@[simp]
lemma mem_fuzzySupport_iff {μ : FuzzySet.LFuzzySet unitInterval X} {x : X} :
    x ∈ fuzzySupport μ ↔ (0 : unitInterval) < μ x := Iff.rfl

/-- Volf's equivalence relation on fuzzy sets (`Equivalence Relation 1a`, Volf 2004):
`μ ~ ν` iff `μ(x) > μ(y) ↔ ν(x) > ν(y)` for all `x, y ∈ X`. -/
@[expose] def volfEquiv (μ ν : FuzzySet.LFuzzySet unitInterval X) : Prop :=
  ∀ x y : X, μ x > μ y ↔ ν x > ν y

lemma volfEquiv_def (μ ν : FuzzySet.LFuzzySet unitInterval X) :
    volfEquiv μ ν ↔ ∀ x y : X, μ x > μ y ↔ ν x > ν y := Iff.rfl

/-- Makamba's equivalence relation on fuzzy sets (`Equivalence Relation 1*`, Makamba 1992):
`μ ~ ν` iff `μ(x) > μ(y) ↔ ν(x) > ν(y)` and `μ(x) = 0 ↔ ν(x) = 0` for all `x, y ∈ X`. -/
@[expose] def makambaEquiv (μ ν : FuzzySet.LFuzzySet unitInterval X) : Prop :=
  (∀ x y : X, μ x > μ y ↔ ν x > ν y) ∧ (∀ x : X, μ x = 0 ↔ ν x = 0)

lemma makambaEquiv_def (μ ν : FuzzySet.LFuzzySet unitInterval X) :
    makambaEquiv μ ν ↔
      (∀ x y : X, μ x > μ y ↔ ν x > ν y) ∧ (∀ x : X, μ x = 0 ↔ ν x = 0) := Iff.rfl

/-- Murali's preferential equality on fuzzy sets (`Equivalence Relation 1`, Murali 2005):
`μ ~ ν` iff `μ(x) = 1 ↔ ν(x) = 1`, `μ(x) ≥ μ(y) ↔ ν(x) ≥ ν(y)`, and
`μ(x) = 0 ↔ ν(x) = 0` for all `x, y ∈ X`. -/
@[expose] def preferentialEquiv (μ ν : FuzzySet.LFuzzySet unitInterval X) : Prop :=
  (∀ x : X, μ x = 1 ↔ ν x = 1) ∧
  (∀ x y : X, μ x ≥ μ y ↔ ν x ≥ ν y) ∧
  (∀ x : X, μ x = 0 ↔ ν x = 0)

lemma preferentialEquiv_def (μ ν : FuzzySet.LFuzzySet unitInterval X) :
    preferentialEquiv μ ν ↔
      (∀ x : X, μ x = 1 ↔ ν x = 1) ∧
      (∀ x y : X, μ x ≥ μ y ↔ ν x ≥ ν y) ∧
      (∀ x : X, μ x = 0 ↔ ν x = 0) := Iff.rfl

/-- A fuzzy subgroup `μ : G → [0, 1]` of a group `G` (Rosenfeld 1971; Section 1,
`equivalence:1*`): `μ(xy) ≥ min(μ(x), μ(y))` and `μ(x) = μ(x⁻¹)` for all `x, y ∈ G`. -/
@[ext]
structure FuzzySubgroup (G : Type*) [Group G] where
  /-- The underlying membership grade function `G → [0, 1]`. -/
  memGrade : G → unitInterval
  /-- Subgroup closure condition `min (μ x) (μ y) ≤ μ (x * y)`. -/
  mul_ge_min : ∀ x y : G, min (memGrade x) (memGrade y) ≤ memGrade (x * y)
  /-- Inversion invariance `μ x = μ x⁻¹`. -/
  inv_eq : ∀ x : G, memGrade x = memGrade x⁻¹

instance {G : Type*} [Group G] :
    CoeFun (FuzzySubgroup G) (fun _ ↦ G → unitInterval) :=
  ⟨FuzzySubgroup.memGrade⟩

end FuzzySetNotions

section SpikesAndExtendedEquiv

/-- A configuration of `k` spikes `0 = a_0 < a_1 < a_2 < ⋯ < a_k < a_{k+1} = 1`
in the unit interval `[0, 1]` (Section 1 & Section 3, p. 1–2). -/
@[ext]
structure SpikeConfig (k : ℕ) where
  /-- Boundary and spike points `a_0, a_1, …, a_{k+1}` in `[0, 1]`. -/
  point : Fin (k + 2) → unitInterval
  /-- Left endpoint `a_0 = 0`. -/
  zero_eq : point 0 = 0
  /-- Right endpoint `a_{k+1} = 1`. -/
  last_eq : point (Fin.last (k + 1)) = 1
  /-- Strict ordering `a_0 < a_1 < ⋯ < a_{k+1}`. -/
  strictMono : StrictMono point

namespace SpikeConfig

/-- Canonical equally-spaced `k`-spike configuration `a_i = i / (k + 1)`. -/
noncomputable def equispaced (k : ℕ) : SpikeConfig k where
  point i :=
    ⟨(i : ℝ) / ((k + 1 : ℕ) : ℝ), by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)⟩
  zero_eq := by
    ext
    simp
  last_eq := by
    ext
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simpa [Fin.last] using div_self hk
  strictMono i j hij := by
    change ((i : ℝ) / ((k + 1 : ℕ) : ℝ)) < ((j : ℝ) / ((k + 1 : ℕ) : ℝ))
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (by positivity)

instance (k : ℕ) : Nonempty (SpikeConfig k) := ⟨equispaced k⟩

/-- A membership value `α : unitInterval` lies in `I = [0, 1] \ {a_1, …, a_k}`,
i.e., avoids all `k` interior spikes `a_1, …, a_k`. -/
@[expose] def SpikeAvoid {k : ℕ} (a : SpikeConfig k) (α : unitInterval) : Prop :=
  ∀ i : Fin k, α ≠ a.point i.succ.castSucc

lemma spikeAvoid_iff {k : ℕ} {a : SpikeConfig k} {α : unitInterval} :
    a.SpikeAvoid α ↔ ∀ i : Fin k, α ≠ a.point i.succ.castSucc := Iff.rfl

/-- Zero avoids all spikes because `0 = a_0 < a_{i+1}`. -/
lemma spikeAvoid_zero {k : ℕ} (a : SpikeConfig k) : a.SpikeAvoid 0 := by
  intro i h
  have hlt : a.point 0 < a.point i.succ.castSucc :=
    a.strictMono (Fin.succ_pos i)
  rw [a.zero_eq, ← h] at hlt
  exact lt_irrefl _ hlt

/-- One avoids all spikes because `a_{i+1} < a_{k+1} = 1`. -/
lemma spikeAvoid_one {k : ℕ} (a : SpikeConfig k) : a.SpikeAvoid 1 := by
  intro i h
  have hlt : a.point i.succ.castSucc < a.point (Fin.last (k + 1)) := by
    apply a.strictMono
    simp [Fin.lt_def]
  rw [a.last_eq, ← h] at hlt
  exact lt_irrefl _ hlt

end SpikeConfig

/-- A tight fuzzy subset `μ : X → I` where `I = [0, 1] \ {a_1, …, a_k}` avoids the `k` spikes
of `a : SpikeConfig k` (Section 3, p. 2). -/
@[ext]
structure TightFuzzySet {k : ℕ} (a : SpikeConfig k) (X : Type*) where
  /-- The underlying fuzzy subset `X → [0, 1]`. -/
  toLFuzzySet : FuzzySet.LFuzzySet unitInterval X
  /-- Every membership value avoids the spikes `a_1, …, a_k`. -/
  avoid_spikes : ∀ x : X, a.SpikeAvoid (toLFuzzySet x)

/-- Extended equivalence relation (`Equivalence Relation *` / `Equivalence Relation 2`,
Murali–Nkonkobe Section 1 & Section 3): for `μ, ν ∈ I^X`, `μ ~ ν` iff for all `i = 0, …, k`
and `x, y ∈ X`:
(I) `μ(x) = a_{k+1} ↔ ν(x) = a_{k+1}`,
(II) `a_{i+1} > μ(x) ≥ μ(y) > a_i ↔ a_{i+1} > ν(x) ≥ ν(y) > a_i`,
(III) `μ(x) = a_0 ↔ ν(x) = a_0`. -/
@[expose] def extendedEquiv {k : ℕ} (a : SpikeConfig k) {X : Type*}
    (μ ν : FuzzySet.LFuzzySet unitInterval X) : Prop :=
  (∀ x : X, μ x = a.point (Fin.last (k + 1)) ↔ ν x = a.point (Fin.last (k + 1))) ∧
  (∀ i : Fin (k + 1), ∀ x y : X,
    (a.point i.succ > μ x ∧ μ x ≥ μ y ∧ μ y > a.point i.castSucc) ↔
    (a.point i.succ > ν x ∧ ν x ≥ ν y ∧ ν y > a.point i.castSucc)) ∧
  (∀ x : X, μ x = a.point 0 ↔ ν x = a.point 0)

lemma extendedEquiv_def {k : ℕ} (a : SpikeConfig k) {X : Type*}
    (μ ν : FuzzySet.LFuzzySet unitInterval X) :
    extendedEquiv a μ ν ↔
      (∀ x : X, μ x = a.point (Fin.last (k + 1)) ↔ ν x = a.point (Fin.last (k + 1))) ∧
      (∀ i : Fin (k + 1), ∀ x y : X,
        (a.point i.succ > μ x ∧ μ x ≥ μ y ∧ μ y > a.point i.castSucc) ↔
        (a.point i.succ > ν x ∧ ν x ≥ ν y ∧ ν y > a.point i.castSucc)) ∧
      (∀ x : X, μ x = a.point 0 ↔ ν x = a.point 0) := Iff.rfl

/-- Setoid of tight fuzzy subsets `I^X` (with both boundary points `0` and `1` permitted)
under `extendedEquiv a` (representing `\mathcal{F}_{n,2}(k)`). -/
@[expose] def extendedSetoid {k : ℕ} (a : SpikeConfig k) (X : Type*) :
    Setoid (TightFuzzySet a X) where
  r μ ν := extendedEquiv a μ.toLFuzzySet ν.toLFuzzySet
  iseqv :=
    { refl := fun _ ↦ ⟨fun _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
      symm := fun ⟨h1, h2, h3⟩ ↦
        ⟨fun x ↦ (h1 x).symm, fun i x y ↦ (h2 i x y).symm, fun x ↦ (h3 x).symm⟩
      trans := fun ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩ ↦
        ⟨fun x ↦ (h1 x).trans (g1 x),
         fun i x y ↦ (h2 i x y).trans (g2 i x y),
         fun x ↦ (h3 x).trans (g3 x)⟩ }

/-- The quotient set `\mathcal{F}_{X,2}(k)` of equivalence classes of tight fuzzy subsets
`μ : X → [0, 1] \ {a_1, …, a_k}` (both boundary points `0` and `1` allowed). -/
abbrev TightFuzzyClass₂ {k : ℕ} (a : SpikeConfig k) (X : Type*) : Type _ :=
  Quotient (extendedSetoid a X)

/-- Tight fuzzy subsets excluding one boundary point (`0`, so values lie in
`(0, 1] \ {a_1, …, a_k}`), representing `\mathcal{F}_{n,1}(k)` (Section 3, p. 3). -/
abbrev TightFuzzySet₁ {k : ℕ} (a : SpikeConfig k) (X : Type*) : Type _ :=
  {μ : TightFuzzySet a X // ∀ x : X, (0 : unitInterval) < μ.toLFuzzySet x}

/-- Setoid on `TightFuzzySet₁ a X` induced by `extendedEquiv a`. -/
@[expose] def extendedSetoid₁ {k : ℕ} (a : SpikeConfig k) (X : Type*) :
    Setoid (TightFuzzySet₁ a X) where
  r μ ν := extendedEquiv a μ.1.toLFuzzySet ν.1.toLFuzzySet
  iseqv :=
    { refl := fun μ ↦ (extendedSetoid a X).refl μ.1
      symm := fun h ↦ (extendedSetoid a X).symm h
      trans := fun h₁ h₂ ↦ (extendedSetoid a X).trans h₁ h₂ }

/-- The quotient set `\mathcal{F}_{X,1}(k)` of equivalence classes of tight fuzzy subsets
excluding one boundary point (Section 3, p. 3). -/
abbrev TightFuzzyClass₁ {k : ℕ} (a : SpikeConfig k) (X : Type*) : Type _ :=
  Quotient (extendedSetoid₁ a X)

/-- Tight fuzzy subsets excluding both boundary points `0` and `1` (values lie in
`(0, 1) \ {a_1, …, a_k}`), representing `\mathcal{F}_{n,0}(k)` (Section 3, p. 3). -/
abbrev TightFuzzySet₀ {k : ℕ} (a : SpikeConfig k) (X : Type*) : Type _ :=
  {μ : TightFuzzySet a X //
    ∀ x : X, (0 : unitInterval) < μ.toLFuzzySet x ∧ μ.toLFuzzySet x < 1}

/-- Setoid on `TightFuzzySet₀ a X` induced by `extendedEquiv a`. -/
@[expose] def extendedSetoid₀ {k : ℕ} (a : SpikeConfig k) (X : Type*) :
    Setoid (TightFuzzySet₀ a X) where
  r μ ν := extendedEquiv a μ.1.toLFuzzySet ν.1.toLFuzzySet
  iseqv :=
    { refl := fun μ ↦ (extendedSetoid a X).refl μ.1
      symm := fun h ↦ (extendedSetoid a X).symm h
      trans := fun h₁ h₂ ↦ (extendedSetoid a X).trans h₁ h₂ }

/-- The quotient set `\mathcal{F}_{X,0}(k)` of equivalence classes of tight fuzzy subsets
excluding both boundary points `0` and `1` (Section 3, p. 3). -/
abbrev TightFuzzyClass₀ {k : ℕ} (a : SpikeConfig k) (X : Type*) : Type _ :=
  Quotient (extendedSetoid₀ a X)

/-- The number `F_{n,2}(k) = |\mathcal{F}_{n,2}(k)|` of inequivalent fuzzy subsets of `Fin n`
under `extendedEquiv a` with both boundary points `0, 1` permitted. -/
@[expose] noncomputable def tightCard₂ {k : ℕ} (a : SpikeConfig k) (n : ℕ) : ℕ :=
  Nat.card (TightFuzzyClass₂ a (Fin n))

lemma tightCard₂_def {k : ℕ} (a : SpikeConfig k) (n : ℕ) :
    tightCard₂ a n = Nat.card (TightFuzzyClass₂ a (Fin n)) := rfl

/-- The number `F_{n,1}(k) = |\mathcal{F}_{n,1}(k)|` of inequivalent fuzzy subsets of `Fin n`
under `extendedEquiv a` with one boundary point excluded. -/
@[expose] noncomputable def tightCard₁ {k : ℕ} (a : SpikeConfig k) (n : ℕ) : ℕ :=
  Nat.card (TightFuzzyClass₁ a (Fin n))

lemma tightCard₁_def {k : ℕ} (a : SpikeConfig k) (n : ℕ) :
    tightCard₁ a n = Nat.card (TightFuzzyClass₁ a (Fin n)) := rfl

/-- The number `F_{n,0}(k) = |\mathcal{F}_{n,0}(k)|` of inequivalent fuzzy subsets of `Fin n`
under `extendedEquiv a` with both boundary points `0, 1` excluded. -/
@[expose] noncomputable def tightCard₀ {k : ℕ} (a : SpikeConfig k) (n : ℕ) : ℕ :=
  Nat.card (TightFuzzyClass₀ a (Fin n))

lemma tightCard₀_def {k : ℕ} (a : SpikeConfig k) (n : ℕ) :
    tightCard₀ a n = Nat.card (TightFuzzyClass₀ a (Fin n)) := rfl

/-- Closed-form Stirling–binomial formula for `F_{n,0}(k)` in Equation (6):
`\sum_{r=0}^n \binom{k+r}{r} r! S(n, r)`. -/
@[expose] def f₀Formula (k n : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (n + 1), (k + r).choose r * r.factorial * n.stirlingSecond r

lemma f₀Formula_def (k n : ℕ) :
    f₀Formula k n =
      ∑ r ∈ Finset.range (n + 1), (k + r).choose r * r.factorial * n.stirlingSecond r := rfl

/-- Closed-form Stirling–binomial formula for `F_{n,2}(k)` in Theorem 3.3 (`theorem:t`):
`\sum_{i=0}^n \binom{n}{i} \left[\sum_{l=0}^i l! S(i, l) \binom{k+l}{l}\right] 2^{n-i}`. -/
@[expose] def f₂Formula (k n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1),
    n.choose i *
      (∑ l ∈ Finset.range (i + 1), l.factorial * i.stirlingSecond l * (k + l).choose l) *
      2 ^ (n - i)

lemma f₂Formula_def (k n : ℕ) :
    f₂Formula k n =
      ∑ i ∈ Finset.range (n + 1),
        n.choose i *
          (∑ l ∈ Finset.range (i + 1), l.factorial * i.stirlingSecond l * (k + l).choose l) *
          2 ^ (n - i) := rfl

/-- The tight $\alpha$-cut `\mu^{(R_j > R_i)} = \{x \in X : R_j > \mu(x) > R_i\}`
(`Definition (Tight-\alpha-cut)`, Section 3, p. 2). -/
@[expose] def tightAlphaCut {X : Type*} (μ : FuzzySet.LFuzzySet unitInterval X)
    (rLow rHigh : unitInterval) : Set X :=
  {x : X | rHigh > μ x ∧ μ x > rLow}

lemma tightAlphaCut_def {X : Type*} (μ : FuzzySet.LFuzzySet unitInterval X)
    (rLow rHigh : unitInterval) :
    tightAlphaCut μ rLow rHigh = {x : X | rHigh > μ x ∧ μ x > rLow} := rfl

@[simp]
lemma mem_tightAlphaCut_iff {X : Type*} {μ : FuzzySet.LFuzzySet unitInterval X}
    {rLow rHigh : unitInterval} {x : X} :
    x ∈ tightAlphaCut μ rLow rHigh ↔ rHigh > μ x ∧ μ x > rLow := Iff.rfl

end SpikesAndExtendedEquiv

section FlagsAndKeychains

variable {X : Type*}

/-- A flag `X_0 ⊆ X_1 ⊆ ⋯ ⊆ X_m` in `\mathcal{P}(X)` of length `m` starting at `X_0 = ∅`
and ending at `X_m = univ` (Section 1, p. 1 & Section 5, p. 6). -/
@[ext]
structure Flag (X : Type*) (m : ℕ) where
  /-- The chain of subsets `X_0, X_1, …, X_m`. -/
  subset : Fin (m + 1) → Set X
  /-- Initial empty set `X_0 = ∅`. -/
  bot_eq : subset 0 = ∅
  /-- Terminal universe `X_m = univ`. -/
  top_eq : subset (Fin.last m) = Set.univ
  /-- Inclusion monotonicity `X_i ⊆ X_j` for `i ≤ j`. -/
  monotone : Monotone subset

/-- A flag is *maximal* on a finite `n`-element set when `m = n` and each step adds a single
element (`(X_{i+1} \ X_i).encard = 1`) (Section 1, p. 1). -/
@[expose] def Flag.IsMaximal {n : ℕ} (C : Flag X n) : Prop :=
  ∀ i : Fin n, (C.subset i.succ \ C.subset i.castSucc).encard = 1

/-- A flag is *strict* when `X_0 ⊂ X_1 ⊂ ⋯ ⊂ X_m` (Section 5, `proposition:1`). -/
@[expose] def Flag.IsStrict {m : ℕ} (C : Flag X m) : Prop :=
  StrictMono C.subset

/-- A keychain `1 = λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_m ≥ 0` of pins in `[0, 1]` (Section 1, p. 1). -/
@[ext]
structure Keychain (m : ℕ) where
  /-- The sequence of pins `λ_0, λ_1, …, λ_m`. -/
  pin : Fin (m + 1) → unitInterval
  /-- Initial pin `λ_0 = 1`. -/
  zero_eq : pin 0 = 1
  /-- Non-increasing order `λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_m`. -/
  antitone : Antitone pin

/-- A keychain has *strictly distinct* pins `1 = λ_0 > λ_1 > ⋯ > λ_m` (Section 5,
`proposition:1`). -/
@[expose] def Keychain.IsStrict {m : ℕ} (ℓ : Keychain m) : Prop :=
  StrictAnti ℓ.pin

/-- A *tight keychain* with respect to `a : SpikeConfig k`: every pin avoids the spikes
`a_1, …, a_k` (Section 1 & Section 3). -/
@[expose] def Keychain.IsTight {k m : ℕ} (a : SpikeConfig k) (ℓ : Keychain m) : Prop :=
  ∀ i : Fin (m + 1), a.SpikeAvoid (ℓ.pin i)

/-- A pinned flag `(C, ℓ)` of length `m` on `X` (Section 1, p. 1). -/
@[ext]
structure PinnedFlag (X : Type*) (m : ℕ) where
  /-- Underlying flag `C` in `\mathcal{P}(X)`. -/
  flag : Flag X m
  /-- Underlying keychain `ℓ` of pins in `[0, 1]`. -/
  keychain : Keychain m

/-- The fuzzy subset `\mu = \bigvee_{0 \le i \le m} \lambda_i \chi_{X_i}` associated to a
pinned flag `(C, ℓ)` (Section 1, p. 1). -/
noncomputable def PinnedFlag.toFuzzySet {m : ℕ} (P : PinnedFlag X m) :
    FuzzySet.LFuzzySet unitInterval X :=
  ⨆ i : Fin (m + 1), FuzzySet.LFuzzySet.levelSet (P.keychain.pin i) (P.flag.subset i)

lemma PinnedFlag.toFuzzySet_apply {m : ℕ} (P : PinnedFlag X m) (x : X) :
    P.toFuzzySet x =
      ⨆ i : Fin (m + 1), FuzzySet.LFuzzySet.levelSet (P.keychain.pin i) (P.flag.subset i) x := by
  simp [PinnedFlag.toFuzzySet]

end FlagsAndKeychains

end Papers.arxiv_2406_16951
