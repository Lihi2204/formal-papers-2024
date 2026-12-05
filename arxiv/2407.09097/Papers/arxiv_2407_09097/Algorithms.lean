module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Affine CSP Algorithms: `BLP+AIP`, `BA^k`, `CLAP`, and Cohomological `k`-Consistency

This module defines the `IP`/`BLP`/`AIP` relaxations, the `BA^k` (`BLP+AIP`) algorithm,
`CLAP` and `CLAP'`, and cohomological `k`-consistency from Section 5 of `arXiv:2407.09097`
(`journalVersion.tex`), and proves Lemma 5.4
(`lem:cspiso-implies-aip`), soundness of all algorithms, and Lemma 5.6 (`lem:clap-iff-weak`).
-/

public section

namespace Papers.arxiv_2407_09097

universe u v

open FirstOrder Language Structure Finset

/-! ### `IP`, `BLP`, `AIP`, `BLP+AIP`, and `BA^k` (Section 5.2, Lemma 5.4) -/

/-- A variable of `L^{k, A}_IP(B)`: either `λ_{X, f}` for `|X| ≤ k` and `f : X → A`, or
`μ_{R, b, a}` for `R ∈ τ`, `b ∈ R^B`, and `a ∈ R^A`. -/
inductive IPVar (L : Language.{u, v}) (B A : Type*) [L.Structure B] [L.Structure A] (k : ℕ) where
  /-- Assignment variable `λ_{X, f}` for `|X| ≤ k` and `f : X → A`. -/
  | lam (X : {Z : Finset B // Z.card ≤ k}) (f : X.1 → A) : IPVar L B A k
  /-- Constraint tuple variable `μ_{R, b, a}` for `b ∈ R^B` and `a ∈ R^A`. -/
  | mu {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t})
      (a : {t : Fin r → A // RelMap R t}) : IPVar L B A k

/-- `IPVar L B A k` is finite whenever `L`, `B`, and `A` are finite. -/
instance instFiniteIPVar {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Finite (Σ r, L.Relations r)] [Finite B] [Finite A] {k : ℕ} :
    Finite (IPVar L B A k) := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype (Σ r, L.Relations r) := Fintype.ofFinite _
  let _ : Fintype ((Σ X : {Z : Finset B // Z.card ≤ k}, X.1 → A) ⊕
      (Σ rR : (Σ r, L.Relations r), (Fin rR.1 → B) × (Fin rR.1 → A))) := inferInstance
  let f : IPVar L B A k →
      (Σ X : {Z : Finset B // Z.card ≤ k}, X.1 → A) ⊕
      (Σ rR : (Σ r, L.Relations r), (Fin rR.1 → B) × (Fin rR.1 → A)) := fun
    | .lam X g => .inl ⟨X, g⟩
    | .mu R b a => .inr ⟨⟨_, R⟩, b.1, a.1⟩
  refine Finite.of_injective f fun x y h ↦ ?_
  cases x <;> cases y <;> simp only [f, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.mp h
    cases eq_of_heq h'
    rfl
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    obtain ⟨rfl, hR⟩ := Sigma.mk.inj_iff.mp h1
    cases eq_of_heq hR
    rcases Prod.mk.inj (eq_of_heq h2) with ⟨hb, ha⟩
    cases Subtype.ext hb
    cases Subtype.ext ha
    rfl

/-- Canonical finite set of all maps `X → A`. -/
noncomputable def mapFinset {B A : Type*} [Fintype A] (X : Finset B) : Finset (X → A) :=
  (Fintype.ofFinite (X → A)).elems

/-- Membership in `mapFinset`. -/
@[simp]
theorem mem_mapFinset {B A : Type*} [Fintype A] (X : Finset B) (f : X → A) :
    f ∈ mapFinset (B := B) (A := A) X :=
  (Fintype.ofFinite (X → A)).complete f

/-- Canonical finite set of all tuples in relation `R^A`. -/
noncomputable def relTupleFinset {L : Language.{u, v}} {A : Type*} [L.Structure A] [Fintype A]
    {r : ℕ} (R : L.Relations r) : Finset {t : Fin r → A // RelMap R t} :=
  (Fintype.ofFinite {t : Fin r → A // RelMap R t}).elems

/-- Membership in `relTupleFinset`. -/
@[simp]
theorem mem_relTupleFinset {L : Language.{u, v}} {A : Type*} [L.Structure A] [Fintype A]
    {r : ℕ} (R : L.Relations r) (a : {t : Fin r → A // RelMap R t}) :
    a ∈ relTupleFinset (L := L) (A := A) R :=
  (Fintype.ofFinite {t : Fin r → A // RelMap R t}).complete a

/-- The subset `X(b_i) = {b(i(j)) | j ∈ Fin k}` of size at most `k`. -/
noncomputable def tupleImage {B : Type*} {r k : ℕ} (b : Fin r → B) (i : Fin k → Fin r) :
    {Z : Finset B // Z.card ≤ k} :=
  let _ : DecidableEq B := Classical.decEq B
  ⟨Finset.univ.image (fun j : Fin k ↦ b (i j)), Finset.card_image_le.trans (by simp)⟩

/-- Every indexed coordinate `b (i j)` lies in `(tupleImage b i).1`. -/
theorem mem_tupleImage_apply {B : Type*} {r k : ℕ} (b : Fin r → B) (i : Fin k → Fin r)
    (j : Fin k) : b (i j) ∈ (tupleImage b i).1 := by
  classical
  exact Finset.mem_image_of_mem (fun j : Fin k ↦ b (i j)) (Finset.mem_univ j)

/-- Characterization of membership in `(tupleImage b i).1`. -/
theorem mem_tupleImage_iff {B : Type*} {r k : ℕ} (b : Fin r → B) (i : Fin k → Fin r) (x : B) :
    x ∈ (tupleImage b i).1 ↔ ∃ j : Fin k, b (i j) = x := by
  classical
  simp [tupleImage]

/-- An assignment `Φ : IPVar L B A k → ℚ` solves the system `L^{k, A}_IP(B)` (Equations B1–B3). -/
def IsIPSolution {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] (k : ℕ) (Φ : IPVar L B A k → ℚ) : Prop :=
  -- (B1): ∑_{f : X → A} λ_{X, f} = 1
  (∀ X : {Z : Finset B // Z.card ≤ k},
    ∑ f ∈ mapFinset X.1, Φ (.lam X f) = 1) ∧
  -- (B2): ∑_{f : X → A, f|_Y = g} λ_{X, f} = λ_{Y, g}
  (∀ (X Y : {Z : Finset B // Z.card ≤ k}) (hYX : Y.1 ⊆ X.1) (g : Y.1 → A),
    let _ : DecidablePred (fun f : X.1 → A ↦ (fun y : Y.1 ↦ f ⟨y.1, hYX y.2⟩) = g) :=
      Classical.decPred _
    ∑ f ∈ (mapFinset X.1).filter (fun f : X.1 → A ↦ (fun y : Y.1 ↦ f ⟨y.1, hYX y.2⟩) = g),
      Φ (.lam X f) = Φ (.lam Y g)) ∧
  -- (B3): ∑_{a ∈ R^A, ∀ j, a (i j) = f (b (i j))} μ_{R, b, a} = λ_{X(b_i), f}
  (∀ {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t}) (i : Fin k → Fin r)
    (f : (tupleImage b.1 i).1 → A),
    let _ : DecidablePred (fun a : {t : Fin r → A // RelMap R t} ↦
      ∀ j : Fin k, a.1 (i j) = f ⟨b.1 (i j), mem_tupleImage_apply b.1 i j⟩) :=
      Classical.decPred _
    ∑ a ∈ (relTupleFinset (L := L) (A := A) R).filter (fun a : {t : Fin r → A // RelMap R t} ↦
      ∀ j : Fin k, a.1 (i j) = f ⟨b.1 (i j), mem_tupleImage_apply b.1 i j⟩),
      Φ (.mu R b a) = Φ (.lam (tupleImage b.1 i) f))

/-- Characterization of `IsIPSolution`. -/
theorem isIPSolution_iff {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} {Φ : IPVar L B A k → ℚ} :
    IsIPSolution k Φ ↔
      (∀ X : {Z : Finset B // Z.card ≤ k}, ∑ f ∈ mapFinset X.1, Φ (.lam X f) = 1) ∧
      (∀ (X Y : {Z : Finset B // Z.card ≤ k}) (hYX : Y.1 ⊆ X.1) (g : Y.1 → A),
        let _ : DecidablePred (fun f : X.1 → A ↦ (fun y : Y.1 ↦ f ⟨y.1, hYX y.2⟩) = g) :=
          Classical.decPred _
        ∑ f ∈ (mapFinset X.1).filter (fun f : X.1 → A ↦ (fun y : Y.1 ↦ f ⟨y.1, hYX y.2⟩) = g),
          Φ (.lam X f) = Φ (.lam Y g)) ∧
      (∀ {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t}) (i : Fin k → Fin r)
        (f : (tupleImage b.1 i).1 → A),
        let _ : DecidablePred (fun a : {t : Fin r → A // RelMap R t} ↦
          ∀ j : Fin k, a.1 (i j) = f ⟨b.1 (i j), mem_tupleImage_apply b.1 i j⟩) :=
          Classical.decPred _
        ∑ a ∈ (relTupleFinset (L := L) (A := A) R).filter (fun a : {t : Fin r → A // RelMap R t} ↦
          ∀ j : Fin k, a.1 (i j) = f ⟨b.1 (i j), mem_tupleImage_apply b.1 i j⟩),
          Φ (.mu R b a) = Φ (.lam (tupleImage b.1 i) f)) :=
  Iff.rfl

/-- `BLP` relaxation `L^{k, A}_BLP(B)`: nonnegative rational solutions of `L^{k, A}_IP(B)`. -/
def IsBLPSolution {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] (k : ℕ) (Φ : IPVar L B A k → ℚ) : Prop :=
  IsIPSolution k Φ ∧ ∀ x, 0 ≤ Φ x

/-- Characterization of `IsBLPSolution`. -/
theorem isBLPSolution_iff {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} {Φ : IPVar L B A k → ℚ} :
    IsBLPSolution k Φ ↔ IsIPSolution k Φ ∧ ∀ x, 0 ≤ Φ x := Iff.rfl

/-- `AIP` relaxation `L^{k, A}_AIP(B)`: integer solutions of `L^{k, A}_IP(B)`. -/
def IsAIPSolution {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] (k : ℕ) (Φ : IPVar L B A k → ℚ) : Prop :=
  IsIPSolution k Φ ∧ ∀ x, ∃ z : ℤ, Φ x = (z : ℚ)

/-- Characterization of `IsAIPSolution`. -/
theorem isAIPSolution_iff {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} {Φ : IPVar L B A k → ℚ} :
    IsAIPSolution k Φ ↔ IsIPSolution k Φ ∧ ∀ x, ∃ z : ℤ, Φ x = (z : ℚ) := Iff.rfl

/-- A relative interior point of a `BLP` polytope restricted by extra zero/one constraints
`extra : (IPVar L B A k → ℚ) → Prop` is a solution whose support covers the support of every
other solution. -/
def IsRelativeInteriorPoint {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] (k : ℕ) (extra : (IPVar L B A k → ℚ) → Prop) (Φ : IPVar L B A k → ℚ) : Prop :=
  IsBLPSolution k Φ ∧ extra Φ ∧
    ∀ x : IPVar L B A k, (∃ Ψ, IsBLPSolution k Ψ ∧ extra Ψ ∧ Ψ x ≠ 0) ↔ Φ x ≠ 0

/-- Characterization of `IsRelativeInteriorPoint`. -/
theorem isRelativeInteriorPoint_iff {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] [Fintype A] {k : ℕ}
    {extra : (IPVar L B A k → ℚ) → Prop} {Φ : IPVar L B A k → ℚ} :
    IsRelativeInteriorPoint k extra Φ ↔
      IsBLPSolution k Φ ∧ extra Φ ∧
        ∀ x : IPVar L B A k, (∃ Ψ, IsBLPSolution k Ψ ∧ extra Ψ ∧ Ψ x ≠ 0) ↔ Φ x ≠ 0 := Iff.rfl

/-- Convex combination of `IP` solutions is an `IP` solution. -/
theorem IsIPSolution.convex_sum {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℚ) (hw : ∑ i ∈ s, w i = 1)
    (Ψ : ι → IPVar L B A k → ℚ) (hΨ : ∀ i ∈ s, IsIPSolution k (Ψ i)) :
    IsIPSolution k (fun x ↦ ∑ i ∈ s, w i * Ψ i x) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro X
    rw [Finset.sum_comm]
    calc ∑ i ∈ s, ∑ f ∈ mapFinset X.1, w i * Ψ i (.lam X f)
        = ∑ i ∈ s, w i * ∑ f ∈ mapFinset X.1, Ψ i (.lam X f) :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i ∈ s, w i * 1 := Finset.sum_congr rfl fun i hi ↦ by rw [(hΨ i hi).1 X]
      _ = 1 := by simpa using hw
  · intro X Y hYX g
    dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.mul_sum, (hΨ i hi).2.1 X Y hYX g]
  · intro r R b idx f
    dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.mul_sum]
    exact congrArg (w i * ·) ((hΨ i hi).2.2 R b idx f)

/-- Whenever `IPVar L B A k` is finite and `extra` is closed under convex combinations of `BLP`
solutions, a relative interior point exists iff the restricted `BLP` is feasible. -/
theorem exists_relativeInteriorPoint_iff {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] [Fintype A] {k : ℕ} [Finite (IPVar L B A k)]
    {extra : (IPVar L B A k → ℚ) → Prop}
    (hconv : ∀ (s : Finset (IPVar L B A k)) (w : IPVar L B A k → ℚ),
      (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 →
      ∀ (Ψ : IPVar L B A k → IPVar L B A k → ℚ),
      (∀ i ∈ s, IsBLPSolution k (Ψ i) ∧ extra (Ψ i)) →
      extra (fun x ↦ ∑ i ∈ s, w i * Ψ i x)) :
    (∃ Φ, IsRelativeInteriorPoint k extra Φ) ↔ (∃ Φ, IsBLPSolution k Φ ∧ extra Φ) := by
  classical
  let _ : Fintype (IPVar L B A k) := Fintype.ofFinite _
  constructor
  · rintro ⟨Φ, hblp, hex, _⟩; exact ⟨Φ, hblp, hex⟩
  · rintro ⟨Φ₀, hblp₀, hex₀⟩
    let S : Finset (IPVar L B A k) := Finset.univ.filter fun x ↦
      ∃ Ψ, IsBLPSolution k Ψ ∧ extra Ψ ∧ Ψ x ≠ 0
    by_cases hS : S.Nonempty
    · have hex : ∀ x : IPVar L B A k, ∃ Ψ, IsBLPSolution k Ψ ∧ extra Ψ ∧
          (x ∈ S → Ψ x ≠ 0) := by
        intro x
        by_cases hx : x ∈ S
        · obtain ⟨Ψ, h1, h2, h3⟩ := (Finset.mem_filter.mp hx).2
          exact ⟨Ψ, h1, h2, fun _ ↦ h3⟩
        · exact ⟨Φ₀, hblp₀, hex₀, fun h ↦ absurd h hx⟩
      choose Ψ hΨ_blp hΨ_ex hΨ_nz using hex
      let w : IPVar L B A k → ℚ := fun _ ↦ (S.card : ℚ)⁻¹
      have hcard_pos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hS.card_pos
      have hw_nonneg : ∀ i ∈ S, 0 ≤ w i := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
      have hw_sum : ∑ i ∈ S, w i = 1 := by
        simp [w, hcard_pos.ne']
      refine ⟨fun x ↦ ∑ i ∈ S, w i * Ψ i x, ?_, ?_, ?_⟩
      · refine ⟨IsIPSolution.convex_sum S w hw_sum Ψ (fun i _ ↦ (hΨ_blp i).1), fun x ↦ ?_⟩
        exact Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nonneg i hi) ((hΨ_blp i).2 x)
      · exact hconv S w hw_nonneg hw_sum Ψ (fun i _ ↦ ⟨hΨ_blp i, hΨ_ex i⟩)
      · intro x
        constructor
        · intro hx
          have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
          have hpos : 0 < w x * Ψ x x := mul_pos (inv_pos.mpr hcard_pos)
            (lt_of_le_of_ne ((hΨ_blp x).2 x) (Ne.symm (hΨ_nz x hxS)))
          have hge : w x * Ψ x x ≤ ∑ i ∈ S, w i * Ψ i x :=
            Finset.single_le_sum (fun i hi ↦ mul_nonneg (hw_nonneg i hi) ((hΨ_blp i).2 x)) hxS
          linarith
        · intro hne
          by_contra hnot
          have hzero : ∀ i ∈ S, Ψ i x = 0 := by
            intro i _
            by_contra hne'
            exact hnot ⟨Ψ i, hΨ_blp i, hΨ_ex i, hne'⟩
          exact hne (Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, mul_zero])
    · refine ⟨Φ₀, hblp₀, hex₀, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ⟨Φ₀, hblp₀, hex₀, hx⟩⟩⟩
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
        (Finset.not_nonempty_iff_eq_empty.mp hS ▸ Finset.notMem_empty x)

/-- The `BA^k` algorithm (with optional extra constraints `extra`, used by `CLAP`):
accepts iff there exists a relative interior point `Φ` of `BLP` (with `extra`) and an `AIP`
solution `Ξ` (with `extra`) satisfying `Ξ x = 0` whenever `Φ x = 0`. -/
def BAkAcceptsWith {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B]
    [Fintype A] (k : ℕ) (extra : (IPVar L B A k → ℚ) → Prop) : Prop :=
  ∃ Φ, IsRelativeInteriorPoint k extra Φ ∧
    ∃ Ξ, IsAIPSolution k Ξ ∧ extra Ξ ∧ ∀ x, Φ x = 0 → Ξ x = 0

/-- Characterization of `BAkAcceptsWith`. -/
theorem bakAcceptsWith_iff {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B]
    [Fintype A] {k : ℕ} {extra : (IPVar L B A k → ℚ) → Prop} :
    BAkAcceptsWith (L := L) (A := A) (B := B) k extra ↔
      ∃ Φ, IsRelativeInteriorPoint k extra Φ ∧
        ∃ Ξ, IsAIPSolution k Ξ ∧ extra Ξ ∧ ∀ x, Φ x = 0 → Ξ x = 0 := Iff.rfl

/-- The `BA^k` algorithm without extra constraints (`BA^1` is `BLP+AIP`). -/
def BAkAccepts (L : Language.{u, v}) (A B : Type*) [L.Structure A] [L.Structure B]
    [Fintype A] (k : ℕ) : Prop :=
  BAkAcceptsWith (L := L) (A := A) (B := B) k (fun _ ↦ True)

/-- Characterization of `BAkAccepts`. -/
theorem bakAccepts_iff {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B]
    [Fintype A] {k : ℕ} :
    BAkAccepts L A B k ↔ BAkAcceptsWith (L := L) (A := A) (B := B) k (fun _ ↦ True) := Iff.rfl

/-- The `BLP+AIP` algorithm is `BA^1`. -/
abbrev BLPAIPAccepts (L : Language.{u, v}) (A B : Type*) [L.Structure A] [L.Structure B]
    [Fintype A] : Prop :=
  BAkAccepts L A B 1

/-- The `AIP` algorithm (Section 6): checks whether `L^{1, A}_AIP(B)` has an integer solution. -/
def AIPAccepts (L : Language.{u, v}) (A B : Type*) [L.Structure A] [L.Structure B]
    [Fintype A] : Prop :=
  ∃ Φ : IPVar L B A 1 → ℚ, IsAIPSolution 1 Φ

/-- Characterization of `AIPAccepts`. -/
theorem aipAccepts_iff {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B]
    [Fintype A] :
    AIPAccepts L A B ↔ ∃ Φ : IPVar L B A 1 → ℚ, IsAIPSolution 1 Φ := Iff.rfl

/-- `AIP` solves `CSP(A)`. -/
def AIPSolves (L : Language.{0, 0}) (A : Type) [L.Structure A] [Fintype A] : Prop :=
  ∀ (B : Type) [Fintype B] [L.Structure B], AIPAccepts L A B ↔ InCSP L A B

/-- Characterization of `AIPSolves`. -/
theorem aipSolves_iff {L : Language.{0, 0}} {A : Type} [L.Structure A] [Fintype A] :
    AIPSolves L A ↔
      ∀ (B : Type) [Fintype B] [L.Structure B], AIPAccepts L A B ↔ InCSP L A B := Iff.rfl

/-- `BA^k` (with width function `k : ℕ → ℕ` of instance size) solves `CSP(A)`. -/
def BAkSolves (L : Language.{0, 0}) (A : Type) [L.Structure A] [Fintype A]
    (k : ℕ → ℕ) : Prop :=
  ∀ (B : Type) [Fintype B] [L.Structure B],
    BAkAccepts L A B (k (Fintype.card B)) ↔ InCSP L A B

/-- Characterization of `BAkSolves`. -/
theorem bakSolves_iff {L : Language.{0, 0}} {A : Type} [L.Structure A] [Fintype A]
    {k : ℕ → ℕ} :
    BAkSolves L A k ↔
      ∀ (B : Type) [Fintype B] [L.Structure B],
        BAkAccepts L A B (k (Fintype.card B)) ↔ InCSP L A B := Iff.rfl

/-- `BLP+AIP` solves `CSP(A)`. -/
def BLPAIPSolves (L : Language.{0, 0}) (A : Type) [L.Structure A] [Fintype A] : Prop :=
  ∀ (B : Type) [Fintype B] [L.Structure B], BLPAIPAccepts L A B ↔ InCSP L A B

/-- Characterization of `BLPAIPSolves`. -/
theorem blpAIPSolves_iff {L : Language.{0, 0}} {A : Type} [L.Structure A] [Fintype A] :
    BLPAIPSolves L A ↔
      ∀ (B : Type) [Fintype B] [L.Structure B], BLPAIPAccepts L A B ↔ InCSP L A B := Iff.rfl

/-- The assignment `Ψ` of Lemma 5.4 (`lem:cspiso-implies-aip`) induced by a solution `Φ` of
`L^{k, A}_CSP(B)`. -/
noncomputable def ipOfWidthK {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    {k : ℕ} (har : ∀ {r : ℕ}, Nonempty (L.Relations r) → r ≤ k)
    (Φ : CSPVar L B A k → ℚ) : IPVar L B A k → ℚ
  | .lam X f => by
      classical
      exact if h : ∃ p : PartialHom L (B := B) (A := A) X.1, (p : X.1 → A) = f then
        Φ ⟨X, h.choose⟩
      else 0
  | .mu (r := r) R b a => by
      classical
      let Xb : Finset B := Finset.univ.image b.1
      have hXb : Xb.card ≤ k :=
        Finset.card_image_le.trans (by simpa using har ⟨R⟩)
      exact if h : ∃ p : PartialHom L (B := B) (A := A) Xb,
          ∀ j : Fin r, p ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩ = a.1 j then
        Φ ⟨⟨Xb, hXb⟩, h.choose⟩
      else 0

/-- Evaluation of `ipOfWidthK` on `.lam` when `f` is a partial homomorphism. -/
theorem ipOfWidthK_lam_of_hom {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    {k : ℕ} (har : ∀ {r : ℕ}, Nonempty (L.Relations r) → r ≤ k) (Φ : CSPVar L B A k → ℚ)
    (X : {Z : Finset B // Z.card ≤ k}) (p : PartialHom L (B := B) (A := A) X.1) :
    ipOfWidthK har Φ (.lam X (p : X.1 → A)) = Φ ⟨X, p⟩ := by
  classical
  simp only [ipOfWidthK]
  have hex : ∃ q : PartialHom L (B := B) (A := A) X.1, (q : X.1 → A) = (p : X.1 → A) := ⟨p, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have huniq : hex.choose = p := DFunLike.coe_injective hex.choose_spec
  rw [huniq]

/-- Evaluation of `ipOfWidthK` on `.lam` when `f` is not a partial homomorphism. -/
theorem ipOfWidthK_lam_of_not_hom {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] {k : ℕ}
    (har : ∀ {r : ℕ}, Nonempty (L.Relations r) → r ≤ k) (Φ : CSPVar L B A k → ℚ)
    (X : {Z : Finset B // Z.card ≤ k}) (f : X.1 → A)
    (hf : ¬ ∃ p : PartialHom L (B := B) (A := A) X.1, (p : X.1 → A) = f) :
    ipOfWidthK har Φ (.lam X f) = 0 := by
  classical
  simp [ipOfWidthK, hf]

/-- Evaluation of `ipOfWidthK` on `.mu` when `b ↦ a` is realized by a partial homomorphism `p`. -/
theorem ipOfWidthK_mu_of_hom {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    {k : ℕ} (har : ∀ {r : ℕ}, Nonempty (L.Relations r) → r ≤ k) (Φ : CSPVar L B A k → ℚ)
    {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t})
    (a : {t : Fin r → A // RelMap R t})
    (p : PartialHom L (B := B) (A := A) (let _ : DecidableEq B := Classical.decEq B
      Finset.univ.image b.1))
    (hp : ∀ j : Fin r,
      let _ : DecidableEq B := Classical.decEq B
      p ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩ = a.1 j) :
    let _ : DecidableEq B := Classical.decEq B
    ipOfWidthK har Φ (.mu R b a) =
      Φ ⟨⟨Finset.univ.image b.1, Finset.card_image_le.trans (by simpa using har ⟨R⟩)⟩, p⟩ := by
  classical
  simp only [ipOfWidthK]
  have hex : ∃ q : PartialHom L (B := B) (A := A) (Finset.univ.image b.1),
      ∀ j : Fin r, q ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩ = a.1 j := ⟨p, hp⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have huniq : hex.choose = p := by
    ext ⟨x, hx⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hex.choose_spec j).trans (hp j).symm
  rw [huniq]

/-- Evaluation of `ipOfWidthK` on `.mu` when `b ↦ a` is not realized by any partial homomorphism. -/
theorem ipOfWidthK_mu_of_not_hom {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    {k : ℕ} (har : ∀ {r : ℕ}, Nonempty (L.Relations r) → r ≤ k) (Φ : CSPVar L B A k → ℚ)
    {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t})
    (a : {t : Fin r → A // RelMap R t})
    (hnot : let _ : DecidableEq B := Classical.decEq B
      ¬ ∃ p : PartialHom L (B := B) (A := A) (Finset.univ.image b.1),
        ∀ j : Fin r, p ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩ = a.1 j) :
    ipOfWidthK har Φ (.mu R b a) = 0 := by
  classical
  simp [ipOfWidthK, hnot]

/-- **Lemma 5.4 (`lem:cspiso-implies-aip`)**: If `k ≥ ar(τ)` and `Φ` solves `L^{k, A}_CSP(B)`,
then `ipOfWidthK har Φ` solves `L^{k, A}_IP(B)`, preserving nonnegativity and integrality. -/
theorem lem_cspiso_implies_aip {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} (har : ∀ {r : ℕ}, Nonempty (L.Relations r) → r ≤ k)
    {Φ : CSPVar L B A k → ℚ} (hΦ : IsWidthKSolution k Φ) :
    IsIPSolution k (ipOfWidthK har Φ) ∧
      ((∀ v, 0 ≤ Φ v) → IsBLPSolution k (ipOfWidthK har Φ)) ∧
      ((∀ v, ∃ z : ℤ, Φ v = (z : ℚ)) → IsAIPSolution k (ipOfWidthK har Φ)) := by
  classical
  have hip : IsIPSolution k (ipOfWidthK har Φ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro X
      rw [← lem_csp_iso_sum_eq_one hΦ X.2]
      symm
      refine Finset.sum_of_injOn (fun p : PartialHom L (B := B) (A := A) X.1 ↦ (p : X.1 → A))
        (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
        (fun _ _ ↦ Finset.mem_coe.mpr (mem_mapFinset X.1 _)) ?_ ?_
      · intro f _ hnot
        apply ipOfWidthK_lam_of_not_hom
        rintro ⟨p, rfl⟩
        exact hnot ⟨p, Finset.mem_coe.mpr (mem_partialHomFinset p), rfl⟩
      · intro p _
        exact (ipOfWidthK_lam_of_hom har Φ X p).symm
    · intro X Y hYX g
      dsimp only
      by_cases hg : ∃ q : PartialHom L (B := B) (A := A) Y.1, (q : Y.1 → A) = g
      · obtain ⟨q, rfl⟩ := hg
        rw [ipOfWidthK_lam_of_hom har Φ Y q, ← lem_csp_iso_subsets hΦ X.2 hYX q]
        symm
        refine Finset.sum_of_injOn (fun p : PartialHom L (B := B) (A := A) X.1 ↦ (p : X.1 → A))
          (fun _ _ _ _ h ↦ DFunLike.coe_injective h) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, mem_partialHomFinset, mem_mapFinset,
            true_and] at hp ⊢
          funext y
          exact congrFun (congrArg DFunLike.coe hp) y
        · intro f hf hnot
          simp only [Finset.mem_filter, mem_mapFinset, true_and] at hf
          apply ipOfWidthK_lam_of_not_hom
          rintro ⟨p, rfl⟩
          apply hnot
          refine ⟨p, ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_filter, mem_partialHomFinset, true_and]
          ext y
          exact congrFun hf y
        · intro p _
          exact (ipOfWidthK_lam_of_hom har Φ X p).symm
      · rw [ipOfWidthK_lam_of_not_hom har Φ Y g hg]
        refine Finset.sum_eq_zero fun f hf ↦ ?_
        simp only [Finset.mem_filter, mem_mapFinset, true_and] at hf
        apply ipOfWidthK_lam_of_not_hom
        rintro ⟨p, rfl⟩
        exact hg ⟨p.restrict hYX, hf⟩
    · intro r R b idx f
      dsimp only
      let Xb : Finset B := Finset.univ.image b.1
      have hXb : Xb.card ≤ k := Finset.card_image_le.trans (by simpa using har ⟨R⟩)
      have hsub : (tupleImage b.1 idx).1 ⊆ Xb := by
        intro x hx
        obtain ⟨j, rfl⟩ := (mem_tupleImage_iff b.1 idx x).mp hx
        exact Finset.mem_image_of_mem b.1 (Finset.mem_univ (idx j))
      by_cases hf : ∃ q : PartialHom L (B := B) (A := A) (tupleImage b.1 idx).1,
          (q : (tupleImage b.1 idx).1 → A) = f
      · obtain ⟨q, rfl⟩ := hf
        rw [ipOfWidthK_lam_of_hom har Φ (tupleImage b.1 idx) q,
          ← lem_csp_iso_subsets hΦ hXb hsub q]
        symm
        let toTuple : PartialHom L (B := B) (A := A) Xb → {t : Fin r → A // RelMap R t} :=
          fun p ↦ ⟨fun j ↦ p ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩,
            p.map_rel R (fun j ↦ ⟨b.1 j, Finset.mem_image_of_mem b.1 (Finset.mem_univ j)⟩) b.2⟩
        refine Finset.sum_of_injOn toTuple ?_ ?_ ?_ ?_
        · intro p₁ _ p₂ _ h
          ext ⟨x, hx⟩
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
          exact congrFun (congrArg Subtype.val h) j
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, mem_partialHomFinset, mem_relTupleFinset,
            true_and] at hp ⊢
          intro j
          have := congrFun (congrArg DFunLike.coe hp)
            ⟨b.1 (idx j), mem_tupleImage_apply b.1 idx j⟩
          simpa [toTuple] using this
        · intro a ha hnot
          simp only [Finset.mem_filter, mem_relTupleFinset, true_and] at ha
          simp only [ipOfWidthK]
          split_ifs with hex
          · exfalso
            apply hnot
            refine ⟨hex.choose, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter, mem_partialHomFinset, true_and]
              ext ⟨x, hx⟩
              obtain ⟨j, rfl⟩ := (mem_tupleImage_iff b.1 idx x).mp hx
              exact (hex.choose_spec (idx j)).trans (ha j)
            · ext j
              exact hex.choose_spec j
          · rfl
        · intro p _
          exact (ipOfWidthK_mu_of_hom har Φ R b (toTuple p) p (fun _ ↦ rfl)).symm
      · rw [ipOfWidthK_lam_of_not_hom har Φ (tupleImage b.1 idx) f hf]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        simp only [Finset.mem_filter, mem_relTupleFinset, true_and] at ha
        simp only [ipOfWidthK]
        split_ifs with hex
        · exfalso
          apply hf
          refine ⟨hex.choose.restrict hsub, ?_⟩
          funext ⟨x, hx⟩
          obtain ⟨j, rfl⟩ := (mem_tupleImage_iff b.1 idx x).mp hx
          simpa using (hex.choose_spec (idx j)).trans (ha j)
        · rfl
  refine ⟨hip, fun hnn ↦ ⟨hip, fun x ↦ ?_⟩, fun hint ↦ ⟨hip, fun x ↦ ?_⟩⟩
  · cases x with
    | lam X f =>
      simp only [ipOfWidthK]
      split_ifs
      · exact hnn _
      · exact le_rfl
    | mu R b a =>
      simp only [ipOfWidthK]
      split_ifs
      · exact hnn _
      · exact le_rfl
  · cases x with
    | lam X f =>
      simp only [ipOfWidthK]
      split_ifs
      · exact hint _
      · exact ⟨0, by simp⟩
    | mu R b a =>
      simp only [ipOfWidthK]
      split_ifs
      · exact hint _
      · exact ⟨0, by simp⟩

/-! ### The `CLAP` and `CLAP'` Algorithms (Section 5.3, Lemma 5.6) -/

/-- A family of candidate images `S_{b, R} ⊆ R^A` for every `R ∈ τ` and `b ∈ R^B`. -/
abbrev CLAPFamily (L : Language.{u, v}) (B A : Type*) [L.Structure B] [L.Structure A] : Type _ :=
  ∀ {r : ℕ} (R : L.Relations r), {t : Fin r → B // RelMap R t} → Set {t : Fin r → A // RelMap R t}

/-- Zeroing constraint induced by a candidate family `S`: `μ_{R', b', a'} = 0` for `a' ∉ S b'`. -/
def CLAPZeroConstraint {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    (S : CLAPFamily L B A) (Φ : IPVar L B A 1 → ℚ) : Prop :=
  ∀ {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t})
    (a : {t : Fin r → A // RelMap R t}), a ∉ S R b → Φ (.mu R b a) = 0

/-- Characterization of `CLAPZeroConstraint`. -/
theorem clapZeroConstraint_iff {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    {S : CLAPFamily L B A} {Φ : IPVar L B A 1 → ℚ} :
    CLAPZeroConstraint S Φ ↔
      ∀ {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t})
        (a : {t : Fin r → A // RelMap R t}), a ∉ S R b → Φ (.mu R b a) = 0 := Iff.rfl

/-- A `CLAP` candidate family `S` is stable under Step 2 of `CLAP` if for every `a ∈ S R b`,
`L^{1, A}_BLP(B)` has a solution with `μ_{R, b, a} = 1` and `CLAPZeroConstraint S`. -/
def IsCLAPStable {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A] [Fintype A]
    (S : CLAPFamily L B A) : Prop :=
  ∀ {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t})
    (a : {t : Fin r → A // RelMap R t}), a ∈ S R b →
    ∃ Φ : IPVar L B A 1 → ℚ, IsBLPSolution 1 Φ ∧ Φ (.mu R b a) = 1 ∧ CLAPZeroConstraint S Φ

/-- Characterization of `IsCLAPStable`. -/
theorem isCLAPStable_iff {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {S : CLAPFamily L B A} :
    IsCLAPStable S ↔
      ∀ {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t})
        (a : {t : Fin r → A // RelMap R t}), a ∈ S R b →
        ∃ Φ : IPVar L B A 1 → ℚ, IsBLPSolution 1 Φ ∧ Φ (.mu R b a) = 1 ∧
          CLAPZeroConstraint S Φ := Iff.rfl

/-- Pointwise order on `CLAPFamily`. -/
def clapLe {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    (S₁ S₂ : CLAPFamily L B A) : Prop :=
  ∀ {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t}), S₁ R b ⊆ S₂ R b

/-- Characterization of `clapLe`. -/
theorem clapLe_iff {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    {S₁ S₂ : CLAPFamily L B A} :
    clapLe S₁ S₂ ↔
      ∀ {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t}), S₁ R b ⊆ S₂ R b :=
  Iff.rfl

/-- The greatest `CLAP`-stable family computed by Steps 1–2 of `CLAP` and `CLAP'`. -/
def clapFixedPoint (L : Language.{u, v}) (B A : Type*) [L.Structure B] [L.Structure A]
    [Fintype A] : CLAPFamily L B A :=
  fun R b ↦ {a | ∃ S : CLAPFamily L B A, IsCLAPStable S ∧ a ∈ S R b}

/-- `clapFixedPoint` is `CLAP`-stable. -/
theorem isCLAPStable_clapFixedPoint (L : Language.{u, v}) (B A : Type*)
    [L.Structure B] [L.Structure A] [Fintype A] :
    IsCLAPStable (clapFixedPoint L B A) := by
  intro r R b a ⟨S, hS, haS⟩
  obtain ⟨Φ, hblp, h1, h0⟩ := hS R b a haS
  refine ⟨Φ, hblp, h1, fun R' b' a' ha' ↦ h0 R' b' a' (fun hmem ↦ ha' ⟨S, hS, hmem⟩)⟩

/-- Every `CLAP`-stable family is contained in `clapFixedPoint`. -/
theorem clapLe_clapFixedPoint {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {S : CLAPFamily L B A} (hS : IsCLAPStable S) :
    clapLe S (clapFixedPoint L B A) :=
  fun _ _ _ ha ↦ ⟨S, hS, ha⟩

/-- Step 3 of `CLAP`/`CLAP'` succeeds: every tuple `b ∈ R^B` retains at least one candidate. -/
def CLAPNonempty (L : Language.{u, v}) (A B : Type*) [L.Structure A] [L.Structure B] [Fintype A] :
    Prop :=
  ∀ {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t}),
    (clapFixedPoint L B A R b).Nonempty

/-- Characterization of `CLAPNonempty`. -/
theorem clapNonempty_iff {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B]
    [Fintype A] :
    CLAPNonempty L A B ↔
      ∀ {r : ℕ} (R : L.Relations r) (b : {t : Fin r → B // RelMap R t}),
        (clapFixedPoint L B A R b).Nonempty := Iff.rfl

/-- `CLAP'` accepts `B` iff Step 3 succeeds and `BA^1` accepts `B` with `CLAPZeroConstraint`
for the fixed point `S*`. -/
def CLAPPrimeAccepts (L : Language.{u, v}) (A B : Type*) [L.Structure A] [L.Structure B]
    [Fintype A] : Prop :=
  CLAPNonempty L A B ∧
    BAkAcceptsWith (L := L) (A := A) (B := B) 1 (CLAPZeroConstraint (clapFixedPoint L B A))

/-- Characterization of `CLAPPrimeAccepts`. -/
theorem clapPrimeAccepts_iff {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B]
    [Fintype A] :
    CLAPPrimeAccepts L A B ↔
      CLAPNonempty L A B ∧
        BAkAcceptsWith (L := L) (A := A) (B := B) 1
          (CLAPZeroConstraint (clapFixedPoint L B A)) := Iff.rfl

/-- `CLAP` accepts `B` iff Step 3 succeeds and either `B` has no constraint tuples and `BA^1`
accepts `B`, or there exist `R, b ∈ R^B, a ∈ S*_{b, R}` such that `BA^1` accepts `B` with
`μ_{R, b, a} = 1` and `CLAPZeroConstraint S*`. -/
def CLAPAccepts (L : Language.{u, v}) (A B : Type*) [L.Structure A] [L.Structure B]
    [Fintype A] : Prop :=
  CLAPNonempty L A B ∧
    ((∀ {r : ℕ} (R : L.Relations r), IsEmpty {t : Fin r → B // RelMap R t}) ∧
        BAkAccepts L A B 1 ∨
      ∃ (r : ℕ) (R : L.Relations r) (b : {t : Fin r → B // RelMap R t})
        (a : {t : Fin r → A // RelMap R t}),
        a ∈ clapFixedPoint L B A R b ∧
        BAkAcceptsWith (L := L) (A := A) (B := B) 1
          (fun Φ ↦ Φ (.mu R b a) = 1 ∧ CLAPZeroConstraint (clapFixedPoint L B A) Φ))

/-- `CLAP` solves `CSP(A)`. -/
def CLAPSolves (L : Language.{0, 0}) (A : Type) [L.Structure A] [Fintype A] : Prop :=
  ∀ (B : Type) [Fintype B] [L.Structure B], CLAPAccepts L A B ↔ InCSP L A B

/-- Characterization of `CLAPSolves`. -/
theorem clapSolves_iff {L : Language.{0, 0}} {A : Type} [L.Structure A] [Fintype A] :
    CLAPSolves L A ↔
      ∀ (B : Type) [Fintype B] [L.Structure B], CLAPAccepts L A B ↔ InCSP L A B := Iff.rfl

/-- `CLAP'` solves `CSP(A)`. -/
def CLAPPrimeSolves (L : Language.{0, 0}) (A : Type) [L.Structure A] [Fintype A] : Prop :=
  ∀ (B : Type) [Fintype B] [L.Structure B], CLAPPrimeAccepts L A B ↔ InCSP L A B

/-- Characterization of `CLAPPrimeSolves`. -/
theorem clapPrimeSolves_iff {L : Language.{0, 0}} {A : Type} [L.Structure A] [Fintype A] :
    CLAPPrimeSolves L A ↔
      ∀ (B : Type) [Fintype B] [L.Structure B], CLAPPrimeAccepts L A B ↔ InCSP L A B := Iff.rfl

/-! ### Cohomological `k`-Consistency (Section 5.4) -/

/-- A family `H` of partial homomorphisms is cohomologically `k`-stable if it is `k`-consistent
and every `f ∈ H(X)` extends to an integer solution of `L^{k, A}_{ℤ-aff}(B, H)` with
`z_{X, f} = 1` and `z_{X, f'} = 0` for `f' ≠ f`. -/
def IsCohomStable {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} (H : KConsistencyFamily L B A k) : Prop :=
  IsKConsistent H ∧
    ∀ (X : {Z : Finset B // Z.card ≤ k}) (f : PartialHom L (B := B) (A := A) X.1),
      f ∈ H X →
      ∃ z : CSPVar L B A k → ℤ, IsZAffineSolution H z ∧
        z ⟨X, f⟩ = 1 ∧ ∀ f', f' ≠ f → z ⟨X, f'⟩ = 0

/-- Characterization of `IsCohomStable`. -/
theorem isCohomStable_iff {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} {H : KConsistencyFamily L B A k} :
    IsCohomStable H ↔
      IsKConsistent H ∧
        ∀ (X : {Z : Finset B // Z.card ≤ k}) (f : PartialHom L (B := B) (A := A) X.1),
          f ∈ H X →
          ∃ z : CSPVar L B A k → ℤ, IsZAffineSolution H z ∧
            z ⟨X, f⟩ = 1 ∧ ∀ f', f' ≠ f → z ⟨X, f'⟩ = 0 := Iff.rfl

/-- Any pointwise union of cohomologically `k`-stable families is cohomologically `k`-stable. -/
theorem isCohomStable_sSup {L : Language.{u, v}} {B A : Type*} [L.Structure B] [L.Structure A]
    [Fintype A] {k : ℕ} (S : Set (KConsistencyFamily L B A k))
    (hS : ∀ H ∈ S, IsCohomStable H) :
    IsCohomStable (sSup S) := by
  classical
  refine ⟨isKConsistent_sSup S (fun H hH ↦ (hS H hH).1), fun X f hf ↦ ?_⟩
  rw [sSup_apply] at hf
  rcases Set.mem_iUnion.mp hf with ⟨⟨H, hHS⟩, hfH⟩
  obtain ⟨z, hz, hz1, hz0⟩ := (hS H hHS).2 X f hfH
  obtain ⟨hz_supp, hz_sum, hz_sub⟩ := isZAffineSolution_iff.mp hz
  have hle : H ≤ sSup S := le_sSup hHS
  refine ⟨z, isZAffineSolution_iff.mpr
    ⟨fun Y g hg ↦ hz_supp Y g (fun hmem ↦ hg (hle Y hmem)), hz_sum, ?_⟩, hz1, hz0⟩
  intro Z Y hYZ g _
  dsimp only
  by_cases hgH : g ∈ H Y
  · exact hz_sub Z Y hYZ g hgH
  · have hzero_rhs : z ⟨Y, g⟩ = 0 := hz_supp Y g hgH
    rw [hzero_rhs]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hp
    exact hz_supp Z p (fun hpH ↦ hgH (hp ▸ (isKConsistent_iff.mp (hS H hHS).1).2 Z Y hYZ p hpH))

/-- The greatest cohomologically `k`-stable family computed by cohomological `k`-consistency. -/
def cohomKConsistency (L : Language.{u, v}) (B A : Type*) [L.Structure B] [L.Structure A]
    [Fintype A] (k : ℕ) : KConsistencyFamily L B A k :=
  sSup {H : KConsistencyFamily L B A k | IsCohomStable H}

/-- `cohomKConsistency` is cohomologically `k`-stable. -/
theorem isCohomStable_cohomKConsistency (L : Language.{u, v}) (B A : Type*)
    [L.Structure B] [L.Structure A] [Fintype A] (k : ℕ) :
    IsCohomStable (cohomKConsistency L B A k) :=
  isCohomStable_sSup _ (fun _ h ↦ h)

/-- Every cohomologically `k`-stable family is contained in `cohomKConsistency`. -/
theorem le_cohomKConsistency_of_isCohomStable {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] [Fintype A] {k : ℕ} {H : KConsistencyFamily L B A k}
    (hH : IsCohomStable H) : H ≤ cohomKConsistency L B A k :=
  le_sSup hH

/-- Cohomological `k`-consistency accepts `B` iff `H*(X)` is nonempty for all `|X| ≤ k`. -/
def CohomAccepts (L : Language.{u, v}) (A B : Type*) [L.Structure A] [L.Structure B]
    [Fintype A] (k : ℕ) : Prop :=
  ∀ X : {Z : Finset B // Z.card ≤ k}, (cohomKConsistency L B A k X).Nonempty

/-- Characterization of `CohomAccepts`. -/
theorem cohomAccepts_iff {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B]
    [Fintype A] {k : ℕ} :
    CohomAccepts L A B k ↔
      ∀ X : {Z : Finset B // Z.card ≤ k}, (cohomKConsistency L B A k X).Nonempty := Iff.rfl

/-- Soundness of cohomological `k`-consistency: every yes-instance is accepted. -/
theorem cohomAccepts_of_inCSP {L : Language.{u, v}} {A B : Type*}
    [L.Structure A] [L.Structure B] [Fintype A] (k : ℕ) (h : InCSP L A B) :
    CohomAccepts L A B k := by
  classical
  obtain ⟨hBA⟩ := inCSP_iff.mp h
  let H : KConsistencyFamily L B A k := fun Z ↦ {PartialHom.ofHom hBA Z.1}
  have hH : IsCohomStable H := by
    refine ⟨isKConsistent_iff.mpr ⟨fun X Y hYX f hf ↦ ⟨PartialHom.ofHom hBA X.1, rfl, by
        have : f = PartialHom.ofHom hBA Y.1 := hf; subst this; simp⟩,
      fun X Y hYX g hg ↦ by
        have : g = PartialHom.ofHom hBA X.1 := hg; subst this; simp [H]⟩, ?_⟩
    intro X f hf
    have hfeq : f = PartialHom.ofHom hBA X.1 := hf
    subst hfeq
    refine ⟨fun v ↦ if v.2 = PartialHom.ofHom hBA v.1.1 then 1 else 0,
      isZAffineSolution_iff.mpr
        ⟨fun Z g hg ↦ by simp [show g ≠ PartialHom.ofHom hBA Z.1 from hg],
         fun Z ↦ by simp,
         fun Z Y hYZ g hg ↦ by
           dsimp only
           have hgeq : g = PartialHom.ofHom hBA Y.1 := hg
           subst hgeq
           have hmem : PartialHom.ofHom hBA Z.1 ∈
               (partialHomFinset (L := L) (B := B) (A := A) Z.1).filter
                 (fun p ↦ p.restrict hYZ = PartialHom.ofHom hBA Y.1) := by simp
           rw [Finset.sum_ite_eq' _ _ (fun _ ↦ (1 : ℤ))]
           simp [hmem]⟩,
      by simp, fun f' hf' ↦ by simp [hf']⟩
  intro X
  exact ⟨PartialHom.ofHom hBA X.1, le_cohomKConsistency_of_isCohomStable hH X rfl⟩

/-- Cohomological `k`-consistency (with width function `k : ℕ → ℕ`) solves `CSP(A)`. -/
def CohomSolves (L : Language.{0, 0}) (A : Type) [L.Structure A] [Fintype A]
    (k : ℕ → ℕ) : Prop :=
  ∀ (B : Type) [Fintype B] [L.Structure B],
    CohomAccepts L A B (k (Fintype.card B)) ↔ InCSP L A B

/-- Characterization of `CohomSolves`. -/
theorem cohomSolves_iff {L : Language.{0, 0}} {A : Type} [L.Structure A] [Fintype A]
    {k : ℕ → ℕ} :
    CohomSolves L A k ↔
      ∀ (B : Type) [Fintype B] [L.Structure B],
        CohomAccepts L A B (k (Fintype.card B)) ↔ InCSP L A B := Iff.rfl

/-! ### Proof of Lemma 5.6 (`lem:clap-iff-weak`) -/

/-- Convexity of `CLAPZeroConstraint`: convex combinations preserve zeroing constraints. -/
theorem CLAPZeroConstraint.convex_sum {L : Language.{u, v}} {B A : Type*}
    [L.Structure B] [L.Structure A] (S : CLAPFamily L B A) {ι : Type*}
    (s : Finset ι) (w : ι → ℚ) (Ψ : ι → IPVar L B A 1 → ℚ)
    (hΨ : ∀ i ∈ s, CLAPZeroConstraint S (Ψ i)) :
    CLAPZeroConstraint S (fun x ↦ ∑ i ∈ s, w i * Ψ i x) := by
  intro r R b a ha
  exact Finset.sum_eq_zero fun i hi ↦ by rw [hΨ i hi R b a ha, mul_zero]

/-- Indicator `IP` solution associated to a global homomorphism `hBA : B →[L] A`. -/
noncomputable def ipOfHom {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B]
    (k : ℕ) (hBA : B →[L] A) : IPVar L B A k → ℚ
  | .lam _ f => by classical exact if f = fun x ↦ hBA x.1 then 1 else 0
  | .mu _ b a => by classical exact if a.1 = fun j ↦ hBA (b.1 j) then 1 else 0

/-- `ipOfHom` is both a `BLP` and an `AIP` solution. -/
theorem isBLP_isAIP_ipOfHom {L : Language.{u, v}} {A B : Type*} [L.Structure A] [L.Structure B]
    [Fintype A] (k : ℕ) (hBA : B →[L] A) :
    IsBLPSolution k (ipOfHom k hBA) ∧ IsAIPSolution k (ipOfHom k hBA) := by
  classical
  have hIP : IsIPSolution k (ipOfHom k hBA) := by
    refine ⟨?_, ?_, ?_⟩
    · intro X; simp [ipOfHom]
    · intro X Y hYX g
      dsimp only
      by_cases hg : g = fun y ↦ hBA y.1
      · subst hg
        simp only [ipOfHom]
        rw [Finset.sum_ite_eq' _ _ (fun _ ↦ (1 : ℚ))]
        simp
      · simp only [ipOfHom]
        rw [Finset.sum_ite_eq' _ _ (fun _ ↦ (1 : ℚ))]
        simp [hg, Ne.symm hg]
    · intro r R b idx f
      dsimp only
      let a₀ : {t : Fin r → A // RelMap R t} := ⟨fun j ↦ hBA (b.1 j), hBA.map_rel' R b.1 b.2⟩
      have hEq : ∀ a : {t : Fin r → A // RelMap R t},
          (a.1 = fun j ↦ hBA (b.1 j)) ↔ a = a₀ := fun a ↦
        ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      by_cases hf : f = fun (x : (tupleImage b.1 idx).1) ↦ hBA x.1
      · subst hf
        have hmem : a₀ ∈ (relTupleFinset (L := L) (A := A) R).filter
            (fun a : {t : Fin r → A // RelMap R t} ↦
              ∀ j : Fin k, a.1 (idx j) = hBA (b.1 (idx j))) := by simp [a₀]
        simp only [ipOfHom]
        simp_rw [hEq]
        rw [Finset.sum_ite_eq' _ _ (fun _ ↦ (1 : ℚ))]
        simp [hmem]
      · have hnot : a₀ ∉ (relTupleFinset (L := L) (A := A) R).filter
            (fun a : {t : Fin r → A // RelMap R t} ↦
              ∀ j : Fin k, a.1 (idx j) =
                f ⟨b.1 (idx j), mem_tupleImage_apply b.1 idx j⟩) := by
          intro hmem
          apply hf
          funext ⟨x, hx⟩
          obtain ⟨j, rfl⟩ := (mem_tupleImage_iff b.1 idx x).mp hx
          exact ((Finset.mem_filter.mp hmem).2 j).symm
        simp only [ipOfHom]
        simp_rw [hEq]
        rw [Finset.sum_ite_eq' _ _ (fun _ ↦ (1 : ℚ))]
        split_ifs <;> simp_all
  refine ⟨⟨hIP, fun x ↦ by cases x <;> dsimp [ipOfHom] <;> split_ifs <;> norm_num⟩,
    ⟨hIP, fun x ↦ by
      cases x <;> dsimp [ipOfHom] <;> split_ifs
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩
      · exact ⟨1, by norm_num⟩
      · exact ⟨0, by norm_num⟩⟩⟩

/-- Soundness of `BA^k`: every yes-instance is accepted. -/
theorem bakAccepts_of_inCSP {L : Language.{u, v}} {A B : Type*}
    [L.Structure A] [L.Structure B] [Finite (Σ r, L.Relations r)] [Finite B] [Fintype A]
    (k : ℕ) (h : InCSP L A B) : BAkAccepts L A B k := by
  obtain ⟨hBA⟩ := inCSP_iff.mp h
  obtain ⟨hblp, haip⟩ := isBLP_isAIP_ipOfHom k hBA
  have hex : ∃ Φ, IsRelativeInteriorPoint k (fun _ ↦ True) Φ :=
    (exists_relativeInteriorPoint_iff (fun _ _ _ _ _ _ ↦ trivial)).mpr ⟨ipOfHom k hBA, hblp,
      trivial⟩
  obtain ⟨Φ, hΦ⟩ := hex
  refine ⟨Φ, hΦ, ipOfHom k hBA, haip, trivial, fun x hx ↦ ?_⟩
  by_contra hne
  exact ((hΦ.2.2 x).mp ⟨ipOfHom k hBA, hblp, trivial, hne⟩) hx

/-- Soundness of `AIP`: every yes-instance is accepted. -/
theorem aipAccepts_of_inCSP {L : Language.{u, v}} {A B : Type*}
    [L.Structure A] [L.Structure B] [Fintype A] (h : InCSP L A B) : AIPAccepts L A B :=
  let ⟨hBA⟩ := inCSP_iff.mp h; ⟨ipOfHom 1 hBA, (isBLP_isAIP_ipOfHom 1 hBA).2⟩

/-- Soundness of `CLAP'`: every yes-instance is accepted. -/
theorem clapPrimeAccepts_of_inCSP {L : Language.{u, v}} {A B : Type*}
    [L.Structure A] [L.Structure B] [Finite (Σ r, L.Relations r)] [Finite B] [Fintype A]
    (h : InCSP L A B) : CLAPPrimeAccepts L A B := by
  obtain ⟨hBA⟩ := inCSP_iff.mp h
  obtain ⟨hblp, haip⟩ := isBLP_isAIP_ipOfHom 1 hBA
  let S₀ : CLAPFamily L B A := fun R b ↦ {⟨fun j ↦ hBA (b.1 j), hBA.map_rel' R b.1 b.2⟩}
  have hS₀ : IsCLAPStable S₀ := by
    intro r R b a ha
    have haeq : a = ⟨fun j ↦ hBA (b.1 j), hBA.map_rel' R b.1 b.2⟩ := ha
    subst haeq
    refine ⟨ipOfHom 1 hBA, hblp, by classical simp [ipOfHom], fun R' b' a' ha' ↦ ?_⟩
    classical
    simp only [ipOfHom]
    have hne : a'.1 ≠ fun j ↦ hBA (b'.1 j) := fun heq ↦ ha' (Subtype.ext heq)
    simp [hne]
  have hzero : CLAPZeroConstraint (clapFixedPoint L B A) (ipOfHom 1 hBA) := by
    intro r R b a ha
    classical
    simp only [ipOfHom]
    have hne : a.1 ≠ fun j ↦ hBA (b.1 j) := fun heq ↦
      ha (clapLe_clapFixedPoint hS₀ R b (Subtype.ext heq))
    simp [hne]
  have hne : CLAPNonempty L A B := fun R b ↦
    ⟨⟨fun j ↦ hBA (b.1 j), hBA.map_rel' R b.1 b.2⟩, clapLe_clapFixedPoint hS₀ R b rfl⟩
  have hrel : ∃ Φ, IsRelativeInteriorPoint 1 (CLAPZeroConstraint (clapFixedPoint L B A)) Φ :=
    (exists_relativeInteriorPoint_iff (extra := CLAPZeroConstraint (clapFixedPoint L B A))
      (fun s w _ _ Ψ hΨ {_r} R b a ha ↦
        CLAPZeroConstraint.convex_sum (clapFixedPoint L B A) s w Ψ
          (fun i hi {_r'} R' b' a' ha' ↦ (hΨ i hi).2 R' b' a' ha') R b a ha)).mpr
      ⟨ipOfHom 1 hBA, hblp, hzero⟩
  obtain ⟨Φ, hΦ⟩ := hrel
  refine ⟨hne, Φ, hΦ, ipOfHom 1 hBA, haip, hzero, fun x hx ↦ ?_⟩
  by_contra hne'
  exact ((hΦ.2.2 x).mp ⟨ipOfHom 1 hBA, hblp, hzero, hne'⟩) hx

/-- Soundness of `CLAP`: every yes-instance is accepted. -/
theorem clapAccepts_of_inCSP {L : Language.{u, v}} {A B : Type*}
    [L.Structure A] [L.Structure B] [Finite (Σ r, L.Relations r)] [Finite B] [Fintype A]
    (h : InCSP L A B) : CLAPAccepts L A B := by
  obtain ⟨hBA⟩ := inCSP_iff.mp h
  obtain ⟨hblp, haip⟩ := isBLP_isAIP_ipOfHom 1 hBA
  have hprime := clapPrimeAccepts_of_inCSP (inCSP_iff.mpr ⟨hBA⟩)
  refine ⟨hprime.1, ?_⟩
  by_cases hemp : ∀ {r : ℕ} (R : L.Relations r), IsEmpty {t : Fin r → B // RelMap R t}
  · exact Or.inl ⟨hemp, bakAccepts_of_inCSP 1 (inCSP_iff.mpr ⟨hBA⟩)⟩
  · right
    push Not at hemp
    obtain ⟨r, R, ⟨b⟩⟩ := hemp
    let a₀ : {t : Fin r → A // RelMap R t} := ⟨fun j ↦ hBA (b.1 j), hBA.map_rel' R b.1 b.2⟩
    let S₀ : CLAPFamily L B A := fun R' b' ↦ {⟨fun j ↦ hBA (b'.1 j), hBA.map_rel' R' b'.1 b'.2⟩}
    have hS₀ : IsCLAPStable S₀ := by
      intro r' R' b' a' ha'
      have haeq : a' = ⟨fun j ↦ hBA (b'.1 j), hBA.map_rel' R' b'.1 b'.2⟩ := ha'
      subst haeq
      refine ⟨ipOfHom 1 hBA, hblp, by classical simp [ipOfHom], fun R'' b'' a'' ha'' ↦ ?_⟩
      classical
      simp only [ipOfHom]
      have hne'' : a''.1 ≠ fun j ↦ hBA (b''.1 j) := fun heq ↦ ha'' (Subtype.ext heq)
      simp [hne'']
    have ha₀_mem : a₀ ∈ clapFixedPoint L B A R b := clapLe_clapFixedPoint hS₀ R b rfl
    have hzero : CLAPZeroConstraint (clapFixedPoint L B A) (ipOfHom 1 hBA) := by
      intro r' R' b' a' ha'
      classical
      simp only [ipOfHom]
      have hne' : a'.1 ≠ fun j ↦ hBA (b'.1 j) := fun heq ↦
        ha' (clapLe_clapFixedPoint hS₀ R' b' (Subtype.ext heq))
      simp [hne']
    have h1 : ipOfHom 1 hBA (.mu R b a₀) = 1 := by classical simp [ipOfHom, a₀]
    let extra := fun Φ : IPVar L B A 1 → ℚ ↦
      Φ (.mu R b a₀) = 1 ∧ CLAPZeroConstraint (clapFixedPoint L B A) Φ
    have hrel : ∃ Φ, IsRelativeInteriorPoint 1 extra Φ :=
      (exists_relativeInteriorPoint_iff (fun s w _ hw Ψ hΨ ↦ by
        refine ⟨?_, CLAPZeroConstraint.convex_sum (clapFixedPoint L B A) s w Ψ
          (fun i hi ↦ (hΨ i hi).2.2)⟩
        calc ∑ i ∈ s, w i * Ψ i (.mu R b a₀)
            = ∑ i ∈ s, w i * 1 := Finset.sum_congr rfl fun i hi ↦ by rw [(hΨ i hi).2.1]
          _ = 1 := by simpa using hw)).mpr ⟨ipOfHom 1 hBA, hblp, h1, hzero⟩
    obtain ⟨Φ, hΦ⟩ := hrel
    refine ⟨r, R, b, a₀, ha₀_mem, Φ, hΦ, ipOfHom 1 hBA, haip, ⟨h1, hzero⟩, fun x hx ↦ ?_⟩
    by_contra hne'
    exact ((hΦ.2.2 x).mp ⟨ipOfHom 1 hBA, hblp, ⟨h1, hzero⟩, hne'⟩) hx

/-- Disjoint union of `B` with a fresh `r`-tuple in relation `T`, used in Lemma 5.6. -/
@[instance_reducible]
private def clapAugmentStruct {L : Language.{0, 0}} [L.IsRelational] {B : Type} [L.Structure B]
    {r₀ : ℕ} (T : L.Relations r₀) : L.Structure (B ⊕ Fin r₀) where
  funMap fn := isEmptyElim fn
  RelMap {r} R t :=
    (∃ t₀ : Fin r → B, t = Sum.inl ∘ t₀ ∧ RelMap R t₀) ∨
      (∃ h : r = r₀, HEq R T ∧ t = fun j ↦ Sum.inr (Fin.cast h j))

/-- Membership transport across an equality of finsets. -/
private theorem mem_of_eq {α : Type*} {s t : Finset α} {a : α} (h : s = t) (ha : a ∈ s) :
    a ∈ t := h ▸ ha

/-- Membership in a singleton finset given an equality proof. -/
private theorem mem_of_eq_singleton {α : Type*} {s : Finset α} {a : α} (h : s = {a}) : a ∈ s := by
  rw [h]; exact Finset.mem_singleton_self a

/-- Lift an `IP` solution on `B` (width 1) to `B ⊕ Fin r₀` by assigning `a₁ ∈ T^A` to the
attached tuple. -/
private noncomputable def liftClapIP {L : Language.{0, 0}} [L.IsRelational]
    {B A : Type} [L.Structure B] [L.Structure A] {r₀ : ℕ} (T : L.Relations r₀)
    (Φ : IPVar L B A 1 → ℚ) (a₁ : {t : Fin r₀ → A // RelMap T t}) :
    @IPVar L (B ⊕ Fin r₀) A (clapAugmentStruct T) _ 1 → ℚ := by
  classical
  let _ : L.Structure (B ⊕ Fin r₀) := clapAugmentStruct T
  exact fun
    | .lam X f =>
      if h0 : X.1 = ∅ then 1
      else
        if h1 : ∃ b : B, X.1 = {Sum.inl b} then
          Φ (.lam ⟨{h1.choose}, by simp⟩
            (fun _ ↦ f ⟨Sum.inl h1.choose, mem_of_eq_singleton h1.choose_spec⟩))
        else
          if h2 : ∃ j : Fin r₀, X.1 = {Sum.inr j} then
            if f ⟨Sum.inr h2.choose, mem_of_eq_singleton h2.choose_spec⟩ =
                a₁.1 h2.choose then 1 else 0
          else 0
    | .mu R b' a =>
      if h2 : ∃ heq : _ = r₀, HEq R T ∧ b'.1 = fun j ↦ Sum.inr (Fin.cast heq j) then
        if a.1 = fun j ↦ a₁.1 (Fin.cast h2.choose j) then 1 else 0
      else
        if h : ∃ t₀ : Fin _ → B, b'.1 = Sum.inl ∘ t₀ ∧ RelMap R t₀ then
          Φ (.mu R ⟨h.choose, h.choose_spec.2⟩ a)
        else 0

/-- Helper: every `X : Finset (B ⊕ Fin r₀)` with `X.card ≤ 1` is empty, `{Sum.inl b}`, or
`{Sum.inr j}`. -/
private theorem finset_card_le_one_cases {α β : Type*} {X : Finset (α ⊕ β)} (hX : X.card ≤ 1) :
    X = ∅ ∨ (∃ a : α, X = {Sum.inl a}) ∨ (∃ b : β, X = {Sum.inr b}) := by
  by_cases hemp : X = ∅
  · exact Or.inl hemp
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hXeq : X = {x} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ Finset.card_le_one.mp hX y hy x hx⟩
    cases x with
    | inl a => exact Or.inr (Or.inl ⟨a, hXeq⟩)
    | inr b => exact Or.inr (Or.inr ⟨b, hXeq⟩)

/-- `liftClapIP` preserves `IsIPSolution 1`, `IsBLPSolution 1`, and `IsAIPSolution 1`. -/
private theorem isIPSolution_liftClapIP {L : Language.{0, 0}} [L.IsRelational]
    {B A : Type} [L.Structure B] [L.Structure A] [Fintype A]
    {r₀ : ℕ} (T : L.Relations r₀) {Φ : IPVar L B A 1 → ℚ} (hΦ : IsIPSolution 1 Φ)
    (a₁ : {t : Fin r₀ → A // RelMap T t}) :
    let _ : L.Structure (B ⊕ Fin r₀) := clapAugmentStruct T
    IsIPSolution 1 (liftClapIP T Φ a₁) := by
  classical
  let _ : L.Structure (B ⊕ Fin r₀) := clapAugmentStruct T
  have hlam_empty : ∀ (X : {Z : Finset (B ⊕ Fin r₀) // Z.card ≤ 1}) (h0 : X.1 = ∅) (f : X.1 → A),
      liftClapIP T Φ a₁ (.lam X f) = 1 := by
    intro X h0 f; simp [liftClapIP, h0]
  have hlam_inl : ∀ (X : {Z : Finset (B ⊕ Fin r₀) // Z.card ≤ 1}) (b : B)
      (hb : X.1 = {Sum.inl b}) (f : X.1 → A),
      liftClapIP T Φ a₁ (.lam X f) =
        Φ (.lam ⟨{b}, by simp⟩ (fun _ ↦ f ⟨Sum.inl b, mem_of_eq_singleton hb⟩)) := by
    intro X b hb f
    have hne : X.1 ≠ ∅ := by rw [hb]; simp
    have hex : ∃ b' : B, X.1 = {Sum.inl b'} := ⟨b, hb⟩
    simp only [liftClapIP, dite_eq_right_of_eq_false (eq_false hne),
      dite_eq_left_of_eq_true (eq_true hex)]
    have hbeq : hex.choose = b := by
      have : ({Sum.inl hex.choose} : Finset (B ⊕ Fin r₀)) = {Sum.inl b} :=
        hex.choose_spec.symm.trans hb
      exact Sum.inl.inj (Finset.singleton_injective this)
    have harg : (⟨Sum.inl hex.choose, mem_of_eq_singleton hex.choose_spec⟩ : X.1) =
        ⟨Sum.inl b, mem_of_eq_singleton hb⟩ := Subtype.ext (congrArg Sum.inl hbeq)
    rw [harg]
    congr 1
    cases hbeq
    rfl
  have hlam_inr : ∀ (X : {Z : Finset (B ⊕ Fin r₀) // Z.card ≤ 1}) (j : Fin r₀)
      (hj : X.1 = {Sum.inr j}) (f : X.1 → A),
      liftClapIP T Φ a₁ (.lam X f) =
        if f ⟨Sum.inr j, mem_of_eq_singleton hj⟩ = a₁.1 j then 1 else 0 := by
    intro X j hj f
    have hne : X.1 ≠ ∅ := by rw [hj]; simp
    have hninl : ¬ ∃ b : B, X.1 = {Sum.inl b} := by
      rintro ⟨b, hb⟩
      have : ({Sum.inl b} : Finset (B ⊕ Fin r₀)) = {Sum.inr j} := hb.symm.trans hj
      exact Sum.inl_ne_inr (Finset.singleton_injective this)
    have hex : ∃ j' : Fin r₀, X.1 = {Sum.inr j'} := ⟨j, hj⟩
    simp only [liftClapIP, dite_eq_right_of_eq_false (eq_false hne),
      dite_eq_right_of_eq_false (eq_false hninl), dite_eq_left_of_eq_true (eq_true hex)]
    have hjeq : hex.choose = j := by
      have : ({Sum.inr hex.choose} : Finset (B ⊕ Fin r₀)) = {Sum.inr j} :=
        hex.choose_spec.symm.trans hj
      exact Sum.inr.inj (Finset.singleton_injective this)
    have harg : (⟨Sum.inr hex.choose, mem_of_eq_singleton hex.choose_spec⟩ : X.1) =
        ⟨Sum.inr j, mem_of_eq_singleton hj⟩ := Subtype.ext (congrArg Sum.inr hjeq)
    rw [harg, hjeq]
  have hsum_lam : ∀ X : {Z : Finset (B ⊕ Fin r₀) // Z.card ≤ 1},
      ∑ f ∈ mapFinset X.1, liftClapIP T Φ a₁ (.lam X f) = 1 := by
    intro X
    rcases finset_card_le_one_cases X.2 with h0 | ⟨b, hb⟩ | ⟨j, hj⟩
    · have huniq : ∀ f g : X.1 → A, f = g := fun f g ↦ funext fun x ↦
        False.elim (Finset.notMem_empty _ (mem_of_eq h0 x.2))
      let f₀ : X.1 → A := fun x ↦ False.elim (Finset.notMem_empty _ (mem_of_eq h0 x.2))
      have hset : mapFinset (A := A) X.1 = {f₀} := by
        ext f
        simp only [mem_mapFinset, Finset.mem_singleton, true_iff]
        exact huniq f f₀
      rw [hset, Finset.sum_singleton, hlam_empty X h0 f₀]
    · have hsum := hΦ.1 ⟨{b}, by simp⟩
      rw [← hsum]
      let eX : X.1 ≃ ({b} : Finset B) :=
        { toFun := fun _ ↦ ⟨b, Finset.mem_singleton_self b⟩
          invFun := fun _ ↦ ⟨Sum.inl b, mem_of_eq_singleton hb⟩
          left_inv := fun x ↦ Subtype.ext
            (Finset.mem_singleton.mp (mem_of_eq hb x.2)).symm
          right_inv := fun y ↦ Subtype.ext (Finset.mem_singleton.mp y.2).symm }
      refine Finset.sum_equiv (Equiv.arrowCongr eX (Equiv.refl A))
        (fun _ ↦ by simp) (fun f _ ↦ ?_)
      rw [hlam_inl X b hb f]
      rfl
    · have hXsub : Subsingleton X.1 := ⟨fun x y ↦ Subtype.ext
        ((Finset.mem_singleton.mp (mem_of_eq hj x.2)).trans
          (Finset.mem_singleton.mp (mem_of_eq hj y.2)).symm)⟩
      let e : (X.1 → A) ≃ A :=
        { toFun := fun f ↦ f ⟨Sum.inr j, mem_of_eq_singleton hj⟩
          invFun := fun a _ ↦ a
          left_inv := fun f ↦ funext fun x ↦ congrArg f (Subsingleton.elim _ _)
          right_inv := fun _ ↦ rfl }
      calc ∑ f ∈ mapFinset X.1, liftClapIP T Φ a₁ (.lam X f)
          = ∑ f ∈ mapFinset X.1, (if e f = a₁.1 j then (1 : ℚ) else 0) :=
            Finset.sum_congr rfl fun f _ ↦ hlam_inr X j hj f
        _ = ∑ a : A, (if a = a₁.1 j then (1 : ℚ) else 0) :=
            Finset.sum_equiv e (fun _ ↦ by simp) (fun _ _ ↦ rfl)
        _ = 1 := by simp
  refine ⟨hsum_lam, ?_, ?_⟩
  · intro X Y hYX g
    dsimp only
    rcases finset_card_le_one_cases Y.2 with hY0 | ⟨b, hYb⟩ | ⟨j, hYj⟩
    · have hsum_eq : ∑ f ∈ (mapFinset X.1).filter (fun f : X.1 → A ↦
          (fun y : Y.1 ↦ f ⟨y.1, hYX y.2⟩) = g), liftClapIP T Φ a₁ (.lam X f) =
          ∑ f ∈ mapFinset X.1, liftClapIP T Φ a₁ (.lam X f) := by
        refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext f; simp only [Finset.mem_filter, mem_mapFinset, true_and, iff_true]
        funext y; exact False.elim (Finset.notMem_empty _ (mem_of_eq hY0 y.2))
      exact (Finset.sum_congr (by ext f; simp) (fun _ _ ↦ rfl)).trans
        (hsum_eq.trans ((hsum_lam X).trans (hlam_empty Y hY0 g).symm))
    · have hXY : X = Y := Subtype.ext (Finset.eq_of_subset_of_card_le hYX
        (by rw [hYb, Finset.card_singleton]; exact X.2)).symm
      subst hXY
      refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans (Finset.sum_singleton _ g)
      ext f; simp
    · have hXY : X = Y := Subtype.ext (Finset.eq_of_subset_of_card_le hYX
        (by rw [hYj, Finset.card_singleton]; exact X.2)).symm
      subst hXY
      refine (Finset.sum_congr ?_ (fun _ _ ↦ rfl)).trans (Finset.sum_singleton _ g)
      ext f; simp
  · intro r R b' idx f
    dsimp only
    have hXbi_eq : (tupleImage b'.1 idx).1 = {b'.1 (idx 0)} := by
      ext x
      rw [mem_tupleImage_iff, Finset.mem_singleton]
      exact ⟨fun ⟨j, hj⟩ ↦ by rw [Fin.eq_zero j] at hj; exact hj.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rcases b'.2 with ⟨t₀, ht₀, hrel⟩ | ⟨heq, hRT, ht_inr⟩
    · have hninr : ¬ ∃ heq : r = r₀, HEq R T ∧ b'.1 = fun j ↦ Sum.inr (Fin.cast heq j) := by
        rintro ⟨heq, _, h⟩
        exact Sum.inl_ne_inr (congrFun (ht₀.symm.trans h) (idx 0))
      have hmu : ∀ a : {t : Fin r → A // RelMap R t},
          liftClapIP T Φ a₁ (.mu R b' a) = Φ (.mu R ⟨t₀, hrel⟩ a) := by
        intro a
        have hex : ∃ t' : Fin r → B, b'.1 = Sum.inl ∘ t' ∧ RelMap R t' := ⟨t₀, ht₀, hrel⟩
        simp only [liftClapIP, dite_eq_right_of_eq_false (eq_false hninr),
          dite_eq_left_of_eq_true (eq_true hex)]
        have hteq : hex.choose = t₀ := funext fun j ↦
          Sum.inl.inj (congrFun (hex.choose_spec.1.symm.trans ht₀) j)
        have hsub : (⟨hex.choose, hex.choose_spec.2⟩ : {t : Fin r → B // RelMap R t}) =
            ⟨t₀, hrel⟩ := Subtype.ext hteq
        rw [hsub]
      have hXbi_inl : (tupleImage b'.1 idx).1 = {Sum.inl (t₀ (idx 0))} := by
        rw [hXbi_eq, ht₀]; rfl
      rw [hlam_inl (tupleImage b'.1 idx) (t₀ (idx 0)) hXbi_inl f]
      have hB3 := hΦ.2.2 R ⟨t₀, hrel⟩ idx
        (fun _ ↦ f ⟨Sum.inl (t₀ (idx 0)), mem_of_eq_singleton hXbi_inl⟩)
      dsimp only at hB3
      have hXbi0 : tupleImage t₀ idx = ⟨{t₀ (idx 0)}, by simp⟩ := by
        apply Subtype.ext
        ext x
        rw [mem_tupleImage_iff, Finset.mem_singleton]
        exact ⟨fun ⟨j, hj⟩ ↦ by rw [Fin.eq_zero j] at hj; exact hj.symm, fun h ↦ ⟨0, h.symm⟩⟩
      have hstep1 : ∑ a ∈ (relTupleFinset (L := L) (A := A) R).filter
            (fun a : {t : Fin r → A // RelMap R t} ↦
              ∀ j : Fin 1, a.1 (idx j) =
                f ⟨b'.1 (idx j), mem_tupleImage_apply b'.1 idx j⟩),
            liftClapIP T Φ a₁ (.mu R b' a) =
          ∑ a ∈ (relTupleFinset (L := L) (A := A) R).filter
            (fun a : {t : Fin r → A // RelMap R t} ↦
              ∀ j : Fin 1, a.1 (idx j) =
                f ⟨Sum.inl (t₀ (idx 0)), mem_of_eq_singleton hXbi_inl⟩),
            Φ (.mu R ⟨t₀, hrel⟩ a) := by
        refine Finset.sum_congr ?_ (fun a _ ↦ hmu a)
        ext a
        simp only [Finset.mem_filter, mem_relTupleFinset, true_and]
        constructor <;> intro ha j
        · have h0 := ha j
          rw [Fin.eq_zero j] at h0 ⊢
          simpa [ht₀] using h0
        · have h0 := ha j
          rw [Fin.eq_zero j] at h0 ⊢
          simpa [ht₀] using h0
      have hstep2 : ∑ a ∈ (relTupleFinset (L := L) (A := A) R).filter
            (fun a : {t : Fin r → A // RelMap R t} ↦
              ∀ j : Fin 1, a.1 (idx j) =
                f ⟨Sum.inl (t₀ (idx 0)), mem_of_eq_singleton hXbi_inl⟩),
            Φ (.mu R ⟨t₀, hrel⟩ a) =
          Φ (.lam (tupleImage t₀ idx)
            (fun _ ↦ f ⟨Sum.inl (t₀ (idx 0)), mem_of_eq_singleton hXbi_inl⟩)) := by
        rw [← hB3]
        exact Finset.sum_congr (by ext a; simp) (fun _ _ ↦ rfl)
      have hstep3 : Φ (.lam (tupleImage t₀ idx)
            (fun _ ↦ f ⟨Sum.inl (t₀ (idx 0)), mem_of_eq_singleton hXbi_inl⟩)) =
          Φ (.lam ⟨{t₀ (idx 0)}, by simp⟩
            (fun _ ↦ f ⟨Sum.inl (t₀ (idx 0)), mem_of_eq_singleton hXbi_inl⟩)) := by
        cases hXbi0; rfl
      refine (Finset.sum_congr (by ext a; simp) (fun _ _ ↦ rfl)).trans
        (hstep1.trans (hstep2.trans hstep3))
    · subst heq
      cases eq_of_heq hRT
      have hmu : ∀ a : {t : Fin r → A // RelMap R t},
          liftClapIP R Φ a₁ (.mu R b' a) = if a = a₁ then 1 else 0 := by
        intro a
        have hex : ∃ heq : r = r, HEq R R ∧ b'.1 = fun j ↦ Sum.inr (Fin.cast heq j) :=
          ⟨rfl, HEq.rfl, ht_inr⟩
        simp only [liftClapIP, dite_eq_left_of_eq_true (eq_true hex)]
        have hEq : (a.1 = fun j ↦ a₁.1 j) ↔ a = a₁ :=
          ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
        simp [hEq]
      have hXbi_inr : (tupleImage b'.1 idx).1 = {Sum.inr (idx 0)} := by rw [hXbi_eq, ht_inr]; rfl
      rw [hlam_inr (tupleImage b'.1 idx) (idx 0) hXbi_inr f]
      simp_rw [hmu]
      rw [Finset.sum_ite_eq' _ _ (fun _ ↦ (1 : ℚ))]
      simp only [Finset.mem_filter, mem_relTupleFinset, true_and]
      have hiff : (∀ j : Fin 1, a₁.1 (idx j) =
            f ⟨b'.1 (idx j), mem_tupleImage_apply b'.1 idx j⟩) ↔
          f ⟨Sum.inr (idx 0), mem_of_eq_singleton hXbi_inr⟩ = a₁.1 (idx 0) := by
        constructor
        · intro h
          have h0 := h 0
          have harg : (⟨b'.1 (idx 0), mem_tupleImage_apply b'.1 idx 0⟩ : (tupleImage b'.1 idx).1) =
              ⟨Sum.inr (idx 0), mem_of_eq_singleton hXbi_inr⟩ :=
            Subtype.ext (by simp [ht_inr])
          rw [harg] at h0
          exact h0.symm
        · intro h j
          rw [Fin.eq_zero j]
          have harg : (⟨b'.1 (idx 0), mem_tupleImage_apply b'.1 idx 0⟩ : (tupleImage b'.1 idx).1) =
              ⟨Sum.inr (idx 0), mem_of_eq_singleton hXbi_inr⟩ :=
            Subtype.ext (by simp [ht_inr])
          rw [harg]
          exact h.symm
      exact if_congr hiff rfl rfl

/-- **Lemma 5.6 (`lem:clap-iff-weak`)**: For every finite relational structure `A` over a finite
vocabulary `L`, `CLAP(A)` solves `CSP(A)` if and only if `CLAP'(A)` solves `CSP(A)`. -/
theorem lem_clap_iff_weak {L : Language.{0, 0}} [L.IsRelational] [Finite (Σ r, L.Relations r)]
    (A : Type) [L.Structure A] [Fintype A] :
    CLAPSolves L A ↔ CLAPPrimeSolves L A := by
  classical
  constructor
  · intro hCLAP B _ _
    constructor
    · intro hPrime
      by_contra hnot
      by_cases hrelA : ∃ (r₀ : ℕ) (T : L.Relations r₀) (a₀ : Fin r₀ → A), RelMap T a₀
      · obtain ⟨r₀, T, a₀, ha₀⟩ := hrelA
        let a₀' : {t : Fin r₀ → A // RelMap T t} := ⟨a₀, ha₀⟩
        let _ : L.Structure (B ⊕ Fin r₀) := clapAugmentStruct T
        have hnotB' : ¬ InCSP L A (B ⊕ Fin r₀) := by
          intro h
          obtain ⟨h⟩ := inCSP_iff.mp h
          apply hnot
          exact inCSP_iff.mpr
            ⟨{ toFun := fun b ↦ h (Sum.inl b)
               map_fun' := fun fn ↦ isEmptyElim fn
               map_rel' := fun R t ht ↦ h.map_rel' R (Sum.inl ∘ t) (Or.inl ⟨t, rfl, ht⟩) }⟩
        obtain ⟨hS_ne, ΦB, hΦB_rip, ΞB, hΞB_aip, hΞB_zero, hΞB_supp⟩ := hPrime
        have hlift_blp : ∀ (Ψ : IPVar L B A 1 → ℚ) (a₁ : {t : Fin r₀ → A // RelMap T t}),
            IsBLPSolution 1 Ψ → IsBLPSolution 1 (liftClapIP T Ψ a₁) := by
          intro Ψ a₁ hΨ
          refine ⟨isIPSolution_liftClapIP T hΨ.1 a₁, fun x ↦ ?_⟩
          cases x <;> unfold liftClapIP <;> dsimp only <;> split_ifs
          all_goals first | exact hΨ.2 _ | norm_num
        have hlift_aip : ∀ (Ψ : IPVar L B A 1 → ℚ) (a₁ : {t : Fin r₀ → A // RelMap T t}),
            IsAIPSolution 1 Ψ → IsAIPSolution 1 (liftClapIP T Ψ a₁) := by
          intro Ψ a₁ hΨ
          refine ⟨isIPSolution_liftClapIP T hΨ.1 a₁, fun x ↦ ?_⟩
          cases x <;> unfold liftClapIP <;> dsimp only <;> split_ifs
          all_goals first | exact hΨ.2 _ | exact ⟨0, Int.cast_zero.symm⟩ |
            exact ⟨1, Int.cast_one.symm⟩
        let SB' : CLAPFamily L (B ⊕ Fin r₀) A := fun {r} R b' ↦
          if h2 : ∃ heq : r = r₀, HEq R T ∧ b'.1 = fun j ↦ Sum.inr (Fin.cast heq j) then
            Set.univ
          else
            if h : ∃ t₀ : Fin r → B, b'.1 = Sum.inl ∘ t₀ ∧ RelMap R t₀ then
              clapFixedPoint L B A R ⟨h.choose, h.choose_spec.2⟩
            else Set.univ
        have hlift_zero : ∀ (Ψ : IPVar L B A 1 → ℚ) (a₁ : {t : Fin r₀ → A // RelMap T t}),
            CLAPZeroConstraint (clapFixedPoint L B A) Ψ →
            CLAPZeroConstraint SB' (liftClapIP T Ψ a₁) := by
          intro Ψ a₁ hΨ r R b' a ha
          simp only [SB'] at ha
          simp only [liftClapIP]
          by_cases h2 : ∃ heq : r = r₀, HEq R T ∧ b'.1 = fun j ↦ Sum.inr (Fin.cast heq j)
          · rw [dite_eq_left_of_eq_true (eq_true h2)] at ha; exact absurd (Set.mem_univ a) ha
          · rw [dite_eq_right_of_eq_false (eq_false h2)] at ha ⊢
            by_cases h1 : ∃ t₀ : Fin r → B, b'.1 = Sum.inl ∘ t₀ ∧ RelMap R t₀
            · rw [dite_eq_left_of_eq_true (eq_true h1)] at ha ⊢
              exact hΨ R ⟨h1.choose, h1.choose_spec.2⟩ a ha
            · rw [dite_eq_right_of_eq_false (eq_false h1)]
        have hSB'_stable : IsCLAPStable SB' := by
          intro r R b' a ha
          simp only [SB'] at ha
          by_cases h2 : ∃ heq : r = r₀, HEq R T ∧ b'.1 = fun j ↦ Sum.inr (Fin.cast heq j)
          · obtain ⟨heq, hRT, ht_inr⟩ := h2
            subst heq
            cases eq_of_heq hRT
            refine ⟨liftClapIP R ΦB a, hlift_blp ΦB a hΦB_rip.1, ?_,
              hlift_zero ΦB a hΦB_rip.2.1⟩
            have hex : ∃ heq : r = r, HEq R R ∧ b'.1 = fun j ↦ Sum.inr (Fin.cast heq j) :=
              ⟨rfl, HEq.rfl, ht_inr⟩
            simp only [liftClapIP, dite_eq_left_of_eq_true (eq_true hex)]
            simp
          · rcases b'.2 with h1 | hbad
            · rw [dite_eq_right_of_eq_false (eq_false h2),
                dite_eq_left_of_eq_true (eq_true h1)] at ha
              obtain ⟨Ψ, hΨ_blp, hΨ_1, hΨ_0⟩ :=
                isCLAPStable_clapFixedPoint L B A R ⟨h1.choose, h1.choose_spec.2⟩ a ha
              refine ⟨liftClapIP T Ψ a₀', hlift_blp Ψ a₀' hΨ_blp, ?_,
                hlift_zero Ψ a₀' hΨ_0⟩
              simp only [liftClapIP, dite_eq_right_of_eq_false (eq_false h2),
                dite_eq_left_of_eq_true (eq_true h1)]
              exact hΨ_1
            · exact absurd hbad h2
        have hSB'_le : clapLe SB' (clapFixedPoint L (B ⊕ Fin r₀) A) :=
          clapLe_clapFixedPoint hSB'_stable
        have hneB' : CLAPNonempty L A (B ⊕ Fin r₀) := by
          intro r R b'
          by_cases h2 : ∃ heq : r = r₀, HEq R T ∧ b'.1 = fun j ↦ Sum.inr (Fin.cast heq j)
          · obtain ⟨heq, hRT, ht_inr⟩ := h2
            subst heq; cases eq_of_heq hRT
            have hex : ∃ heq : r = r, HEq R R ∧ b'.1 = fun j ↦ Sum.inr (Fin.cast heq j) :=
              ⟨rfl, HEq.rfl, ht_inr⟩
            exact ⟨a₀', hSB'_le R b' (by
              simp only [SB', dite_eq_left_of_eq_true (eq_true hex)]
              trivial)⟩
          · rcases b'.2 with h1 | hbad
            · obtain ⟨a, ha⟩ := hS_ne R ⟨h1.choose, h1.choose_spec.2⟩
              exact ⟨a, hSB'_le R b' (by
                simp only [SB', dite_eq_right_of_eq_false (eq_false h2),
                  dite_eq_left_of_eq_true (eq_true h1)]
                exact ha)⟩
            · exact absurd hbad h2
        let bT : {t : Fin r₀ → B ⊕ Fin r₀ // RelMap T t} :=
          ⟨Sum.inr, Or.inr ⟨rfl, HEq.rfl, rfl⟩⟩
        have hbT_inr : ∃ heq : r₀ = r₀, HEq T T ∧ bT.1 = fun j ↦ Sum.inr (Fin.cast heq j) :=
          ⟨rfl, HEq.rfl, rfl⟩
        have hCLAPB' : CLAPAccepts L A (B ⊕ Fin r₀) := by
          refine ⟨hneB', Or.inr ⟨r₀, T, bT, a₀',
            hSB'_le T bT (by simp only [SB', dite_eq_left_of_eq_true (eq_true hbT_inr)]; trivial),
            ?_⟩⟩
          let extra' : (IPVar L (B ⊕ Fin r₀) A 1 → ℚ) → Prop := fun Φ ↦
            Φ (.mu T bT a₀') = 1 ∧ CLAPZeroConstraint (clapFixedPoint L (B ⊕ Fin r₀) A) Φ
          have hmu1 : ∀ (Ψ : IPVar L B A 1 → ℚ), liftClapIP T Ψ a₀' (.mu T bT a₀') = 1 := by
            intro Ψ
            simp only [liftClapIP, dite_eq_left_of_eq_true (eq_true hbT_inr)]
            simp
          have hzero' : ∀ (Ψ : IPVar L B A 1 → ℚ),
              CLAPZeroConstraint (clapFixedPoint L B A) Ψ →
              CLAPZeroConstraint (clapFixedPoint L (B ⊕ Fin r₀) A) (liftClapIP T Ψ a₀') :=
            fun Ψ hΨ {_r} R b' a ha ↦
              hlift_zero Ψ a₀' hΨ R b' a (fun hmem ↦ ha (hSB'_le R b' hmem))
          have hrel : ∃ Φ', IsRelativeInteriorPoint 1 extra' Φ' :=
            (exists_relativeInteriorPoint_iff (fun s w _ hw Ψ hΨ ↦ by
              refine ⟨?_, CLAPZeroConstraint.convex_sum (clapFixedPoint L (B ⊕ Fin r₀) A)
                s w Ψ (fun i hi ↦ (hΨ i hi).2.2)⟩
              calc ∑ i ∈ s, w i * Ψ i (.mu T bT a₀')
                  = ∑ i ∈ s, w i * 1 := Finset.sum_congr rfl fun i hi ↦ by rw [(hΨ i hi).2.1]
                _ = 1 := by simpa using hw)).mpr
              ⟨liftClapIP T ΦB a₀', hlift_blp ΦB a₀' hΦB_rip.1,
                hmu1 ΦB, hzero' ΦB hΦB_rip.2.1⟩
          obtain ⟨Φ', hΦ'⟩ := hrel
          refine ⟨Φ', hΦ', liftClapIP T ΞB a₀', hlift_aip ΞB a₀' hΞB_aip,
            ⟨hmu1 ΞB, hzero' ΞB hΞB_zero⟩, fun x hx ↦ ?_⟩
          have hlift0 : liftClapIP T ΦB a₀' x = 0 := by
            by_contra hne
            exact ((hΦ'.2.2 x).mp ⟨liftClapIP T ΦB a₀', hlift_blp ΦB a₀' hΦB_rip.1,
              ⟨hmu1 ΦB, hzero' ΦB hΦB_rip.2.1⟩, hne⟩) hx
          cases x with
          | lam X f =>
            simp only [liftClapIP] at hlift0 ⊢
            split_ifs at hlift0 ⊢ with h0 h1 h2 h3
            · exact absurd hlift0 one_ne_zero
            · exact hΞB_supp _ hlift0
            · exact absurd hlift0 one_ne_zero
            · rfl
            · rfl
          | mu R b' a =>
            simp only [liftClapIP] at hlift0 ⊢
            split_ifs at hlift0 ⊢ with h2 h3 h1
            · exact absurd hlift0 one_ne_zero
            · rfl
            · exact hΞB_supp _ hlift0
            · rfl
        exact hnotB' ((hCLAP (B ⊕ Fin r₀)).mp hCLAPB')
      · -- All relations of `A` are empty
        push Not at hrelA
        by_cases hB : ∃ (r : ℕ) (R : L.Relations r) (b : Fin r → B), RelMap R b
        · obtain ⟨r, R, b, hb⟩ := hB
          obtain ⟨a, _⟩ := hPrime.1 R ⟨b, hb⟩
          exact hrelA r R a.1 a.2
        · push Not at hB
          by_cases hA : Nonempty A
          · obtain ⟨a₀⟩ := hA
            exact hnot (inCSP_iff.mpr
              ⟨{ toFun := fun _ ↦ a₀
                 map_fun' := fun fn ↦ isEmptyElim fn
                 map_rel' := fun R t ht ↦ absurd ht (hB _ R t) }⟩)
          · by_cases hBne : Nonempty B
            · obtain ⟨b₀⟩ := hBne
              obtain ⟨_, Φ, hΦ, _⟩ := hPrime
              have h1 := hΦ.1.1.1 ⟨{b₀}, by simp⟩
              have hemp : mapFinset (A := A) ({b₀} : Finset B) = ∅ := by
                ext f
                simp only [mem_mapFinset, Finset.notMem_empty, iff_false]
                exact fun _ ↦ hA ⟨f ⟨b₀, Finset.mem_singleton_self b₀⟩⟩
              rw [hemp, Finset.sum_empty] at h1
              norm_num at h1
            · exact hnot (inCSP_iff.mpr
                ⟨{ toFun := fun b ↦ False.elim (hBne ⟨b⟩)
                   map_fun' := fun fn ↦ isEmptyElim fn
                   map_rel' := fun R t ht ↦ absurd ht (hB _ R t) }⟩)
    · exact clapPrimeAccepts_of_inCSP
  · intro hPrime B _ _
    constructor
    · intro hCLAP
      refine (hPrime B).mp ⟨hCLAP.1, ?_⟩
      rcases hCLAP.2 with ⟨hemp, Φ, hΦ, Ξ, hΞ, _, hsupp⟩ | ⟨r, R, b, a, _, Φ, hΦ, Ξ, hΞ, hΞex,
        hsupp⟩
      · have htriv : ∀ Ψ : IPVar L B A 1 → ℚ, CLAPZeroConstraint (clapFixedPoint L B A) Ψ :=
          fun _ _ R' b' _ _ ↦ (hemp R').elim b'
        refine ⟨Φ, ⟨hΦ.1, htriv Φ, fun x ↦ ?_⟩, Ξ, hΞ, htriv Ξ, hsupp⟩
        rw [← hΦ.2.2 x]
        exact ⟨fun ⟨Ψ, h1, _, h3⟩ ↦ ⟨Ψ, h1, trivial, h3⟩,
               fun ⟨Ψ, h1, _, h3⟩ ↦ ⟨Ψ, h1, htriv Ψ, h3⟩⟩
      · have hrel : ∃ Φ', IsRelativeInteriorPoint 1
            (CLAPZeroConstraint (clapFixedPoint L B A)) Φ' :=
          (exists_relativeInteriorPoint_iff (extra := CLAPZeroConstraint (clapFixedPoint L B A))
            (fun s w _ _ Ψ hΨ {_r} R' b' a' ha' ↦
              CLAPZeroConstraint.convex_sum (clapFixedPoint L B A) s w Ψ
                (fun i hi {_r'} R'' b'' a'' ha'' ↦ (hΨ i hi).2 R'' b'' a'' ha'')
                R' b' a' ha')).mpr
              ⟨Φ, hΦ.1, hΦ.2.1.2⟩
        obtain ⟨Φ', hΦ'⟩ := hrel
        refine ⟨Φ', hΦ', Ξ, hΞ, hΞex.2, fun x hx ↦ hsupp x ?_⟩
        by_contra hne
        exact ((hΦ'.2.2 x).mp ⟨Φ, hΦ.1, hΦ.2.1.2, hne⟩) hx
    · exact clapAccepts_of_inCSP

end Papers.arxiv_2407_09097
