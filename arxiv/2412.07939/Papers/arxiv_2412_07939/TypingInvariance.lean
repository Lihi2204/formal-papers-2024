module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sotirios Henning, "A Monadic Calculus with
   Episodic Flows", arXiv:2412.07939, https://arxiv.org/abs/2412.07939. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Papers.arxiv_2412_07939.EncodingLogic

import Mathlib.Data.Nat.Prime.Basic

/-!
# Typing and Invariance for Episodic Flows

Formalization of Subsections 2.4 (Typing) and 2.5 (Invariance) of Sotirios Henning,
*A Monadic Calculus with Episodic Flows* (`arXiv:2412.07939`, `main.tex:420-500`).

## Main definitions

- `TypedFlow`, `TypedFlow.morphismStructure` ($\mu\Lambda$), `TypedFlow.partialMorphismStructure`
  ($\pi\Lambda$), `TypedFlow.SameType` ($\varphi \sim \varphi'$), and `TypedFlow.Precedes`
  ($\varphi \vdash \varphi'$) (`def:MorphismStructure`, `def:Type`, `main.tex:422-453`).
- `InvariantGroup`, `InvDivides` ($\chi_a \mid \chi_b$), `primeInvariantGroup`,
  `StructureSymbol` ($\{U, N, P\}$), and `StructuralInvariant` (`main.tex:471-479`).
- `intersectionLattice` ($\Lambda_N$) and `unionLattice` ($\Lambda_U$) (`main.tex:481-499`).

## Main results

- `TypedFlow.sameType_equivalence`, `same_lattice_not_sameType_witness`,
  `TypedFlow.SameType.precedes`, and `TypedFlow.precedes_refl`.
- `primeInvariantGroup_divides_iff_dvd`: exact equivalence between `InvDivides` in the prime
  invariant group on `ℚˣ` and natural-number divisibility on positive integers.
- `inspection_intersectionLattice` and `inspection_unionLattice`: selection behavior of
  intersection-type and union-type process lattices.
-/

public section

namespace Papers.arxiv_2412_07939

/-! ### Subsection 2.4: Typing (`main.tex:420-453`) -/

/-- A flow equipped with its horizontal ($\sigma_{ij}, \Sigma_i$) and vertical
($\theta_{ij}, \Theta_j$) morphism labels drawn from a carrier `M`
(Proposition 1.1 diagram, `main.tex:169-175`, and Subsection 2.4, `main.tex:422-453`). -/
structure TypedFlow (M : Type*) : Type _ where
  /-- Underlying $m \times n$ process lattice. -/
  lattice : ProcessLattice
  /-- Horizontal morphisms: $\sigma_{ij}$ for $j < n - 1$ and $\Sigma_i$ for $j = n - 1$. -/
  horiz : Matrix (Fin lattice.rows) (Fin lattice.cols) M
  /-- Vertical morphisms: $\theta_{ij}$ for $i < m - 1$ and $\Theta_j$ for $i = m - 1$. -/
  vert : Matrix (Fin lattice.rows) (Fin lattice.cols) M

/-- The $2m \times n$ **morphism structure** $\mu\Lambda$ of a typed $m \times n$ flow
(Definition 2.14, `def:MorphismStructure`, `main.tex:422-431`).
0-indexed even row `2i` (1-indexed `2i - 1`) holds $\sigma_{ij}$ / $\Sigma_i$, and odd row
`2i + 1` (1-indexed `2i`) holds $\theta_{ij}$ / $\Theta_j$, placing $\Theta_j$ on row $2m$
(resolving the typo "row $m$" at `main.tex:429`, which would collide with row `1` when $m = 1$). -/
def TypedFlow.morphismStructure {M : Type*} (φ : TypedFlow M) :
    Matrix (Fin (2 * φ.lattice.rows)) (Fin φ.lattice.cols) M :=
  Matrix.of (fun r c =>
    if r.val % 2 = 0 then
      φ.horiz ⟨r.val / 2, by omega⟩ c
    else
      φ.vert ⟨r.val / 2, by omega⟩ c)

/-- Witness that 1-indexed row $m$ collides with row $2i - 1$ at $m = 1, i = 1$, whereas row $2m$
is always even and disjoint from all odd rows $2i - 1$ (see Formalization Notes on
`def:MorphismStructure`, `main.tex:429`). -/
theorem morphismStructure_row_m_collision_at_one :
    ∃ m i : ℕ, 1 ≤ m ∧ 1 ≤ i ∧ i ≤ m ∧ 2 * i - 1 = m ∧ 2 * i - 1 ≠ 2 * m :=
  ⟨1, 1, le_refl 1, le_refl 1, le_refl 1, rfl, by decide⟩

/-- The $(2m - 1) \times (n - 1)$ **partial morphism structure** $\pi\Lambda$ of a typed
$m \times n$ flow, omitting the last row ($\Theta_j$) and last column ($\Sigma_i$ and
$\theta_{i, n}$) (Definition 2.15, `main.tex:433-440`). -/
def TypedFlow.partialMorphismStructure {M : Type*} (φ : TypedFlow M) :
    Matrix (Fin (2 * φ.lattice.rows - 1)) (Fin (φ.lattice.cols - 1)) M :=
  Matrix.of (fun r c =>
    φ.morphismStructure ⟨r.val, by omega⟩ ⟨c.val, by omega⟩)

/-- Two typed flows are **of the same type** ($\varphi \sim \varphi'$) when they have identical
dimensions and identical morphism structures $\mu\Lambda = \mu\Lambda'$
(Definition 2.16, `def:Type`, `main.tex:444-446`). -/
def TypedFlow.SameType {M : Type*} (φ φ' : TypedFlow M) : Prop :=
  ∃ (hrows : φ.lattice.rows = φ'.lattice.rows) (hcols : φ.lattice.cols = φ'.lattice.cols),
    ∀ (r : Fin (2 * φ.lattice.rows)) (c : Fin φ.lattice.cols),
      φ.morphismStructure r c =
        φ'.morphismStructure (r.cast (congrArg (2 * ·) hrows)) (c.cast hcols)

/-- Characterization of `TypedFlow.SameType`. -/
theorem TypedFlow.sameType_iff {M : Type*} (φ φ' : TypedFlow M) :
    φ.SameType φ' ↔
      ∃ (hrows : φ.lattice.rows = φ'.lattice.rows) (hcols : φ.lattice.cols = φ'.lattice.cols),
        ∀ (r : Fin (2 * φ.lattice.rows)) (c : Fin φ.lattice.cols),
          φ.morphismStructure r c =
            φ'.morphismStructure (r.cast (congrArg (2 * ·) hrows)) (c.cast hcols) := by rfl

/-- `TypedFlow.SameType` is reflexive. -/
theorem TypedFlow.SameType.refl {M : Type*} (φ : TypedFlow M) : φ.SameType φ :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

/-- `TypedFlow.SameType` is symmetric. -/
theorem TypedFlow.SameType.symm {M : Type*} {φ φ' : TypedFlow M} (h : φ.SameType φ') :
    φ'.SameType φ := by
  rcases h with ⟨hrows, hcols, hμ⟩
  refine ⟨hrows.symm, hcols.symm, fun r c => ?_⟩
  have h1 := hμ (r.cast (congrArg (2 * ·) hrows.symm)) (c.cast hcols.symm)
  simpa using h1.symm

/-- `TypedFlow.SameType` is transitive. -/
theorem TypedFlow.SameType.trans {M : Type*} {φ₁ φ₂ φ₃ : TypedFlow M}
    (h₁₂ : φ₁.SameType φ₂) (h₂₃ : φ₂.SameType φ₃) : φ₁.SameType φ₃ := by
  rcases h₁₂ with ⟨hr₁₂, hc₁₂, hμ₁₂⟩
  rcases h₂₃ with ⟨hr₂₃, hc₂₃, hμ₂₃⟩
  refine ⟨hr₁₂.trans hr₂₃, hc₁₂.trans hc₂₃, fun r c => ?_⟩
  rw [hμ₁₂ r c, hμ₂₃]
  rfl

/-- Same-type is an equivalence relation on typed flows (`def:Type`, `main.tex:444-446`). -/
theorem TypedFlow.sameType_equivalence (M : Type*) :
    Equivalence (TypedFlow.SameType (M := M)) :=
  ⟨TypedFlow.SameType.refl, TypedFlow.SameType.symm, TypedFlow.SameType.trans⟩

/-- Witness for the remark at `main.tex:452`: two typed flows can share the exact same underlying
process lattice ($\Lambda = \Lambda'$) without having the same type ($\varphi \nsim \varphi'$). -/
theorem same_lattice_not_sameType_witness :
    ∃ φ₁ φ₂ : TypedFlow ℕ, φ₁.lattice = φ₂.lattice ∧ ¬φ₁.SameType φ₂ := by
  let Λ := singletonLattice (.episodic .omegaStar)
  let φ₁ : TypedFlow ℕ := ⟨Λ, Matrix.of (fun _ _ => 0), Matrix.of (fun _ _ => 0)⟩
  let φ₂ : TypedFlow ℕ := ⟨Λ, Matrix.of (fun _ _ => 1), Matrix.of (fun _ _ => 0)⟩
  refine ⟨φ₁, φ₂, rfl, ?_⟩
  rintro ⟨_, _, hμ⟩
  have h00 := hμ ⟨0, by decide⟩ ⟨0, Nat.one_pos⟩
  change (0 : ℕ) = 1 at h00
  exact Nat.zero_ne_one h00

/-- A typed flow $\varphi$ **precedes** $\varphi'$ ($\varphi \vdash \varphi'$) when $\mu\Lambda'$
contains $\pi\Lambda$ as a contiguous block submatrix (Definition 2.17, `main.tex:448-450`). -/
def TypedFlow.Precedes {M : Type*} (φ φ' : TypedFlow M) : Prop :=
  ∃ (r₀ c₀ : ℕ)
    (hr : r₀ + (2 * φ.lattice.rows - 1) ≤ 2 * φ'.lattice.rows)
    (hc : c₀ + (φ.lattice.cols - 1) ≤ φ'.lattice.cols),
    ∀ (r : Fin (2 * φ.lattice.rows - 1)) (c : Fin (φ.lattice.cols - 1)),
      φ'.morphismStructure ⟨r₀ + r.val, by omega⟩ ⟨c₀ + c.val, by omega⟩ =
        φ.partialMorphismStructure r c

/-- Characterization of `TypedFlow.Precedes`. -/
theorem TypedFlow.precedes_iff {M : Type*} (φ φ' : TypedFlow M) :
    φ.Precedes φ' ↔
      ∃ (r₀ c₀ : ℕ)
        (hr : r₀ + (2 * φ.lattice.rows - 1) ≤ 2 * φ'.lattice.rows)
        (hc : c₀ + (φ.lattice.cols - 1) ≤ φ'.lattice.cols),
        ∀ (r : Fin (2 * φ.lattice.rows - 1)) (c : Fin (φ.lattice.cols - 1)),
          φ'.morphismStructure ⟨r₀ + r.val, by omega⟩ ⟨c₀ + c.val, by omega⟩ =
            φ.partialMorphismStructure r c := by rfl

/-- Having the same type implies precedence ($\varphi \sim \varphi' \implies \varphi \vdash
\varphi'$). -/
theorem TypedFlow.SameType.precedes {M : Type*} {φ φ' : TypedFlow M} (h : φ.SameType φ') :
    φ.Precedes φ' := by
  rcases h with ⟨hrows, hcols, hμ⟩
  refine ⟨0, 0, by omega, by omega, fun r c => ?_⟩
  have h1 := hμ ⟨r.val, by omega⟩ ⟨c.val, by omega⟩
  simpa [TypedFlow.partialMorphismStructure] using h1.symm

/-- Precedence is reflexive on typed flows. -/
theorem TypedFlow.precedes_refl {M : Type*} (φ : TypedFlow M) : φ.Precedes φ :=
  (TypedFlow.SameType.refl φ).precedes

/-! ### Subsection 2.5: Invariance (`main.tex:454-500`) -/

/-- A **group of invariants** $\mathcal{X} = (\mathbb{X}, \cdot)$ equipped with its distinguished
set $\mathbf{X} \subset \mathbb{X}$ of **initial invariants**
(Definition 2.18, `main.tex:471-473`). -/
structure InvariantGroup (X : Type*) [CommGroup X] where
  /-- The subset $\mathbf{X} \subset \mathbb{X}$ of prime/initial invariants. -/
  initialInvariants : Set X

/-- Divisibility relation $\chi_a \mid \chi_b$ in an invariant group: $\chi_b = \chi_a \cdot c$
where $c$ lies in the submonoid generated by the initial invariants
(Definition 2.18, `main.tex:472-473`). -/
def InvDivides {X : Type*} [CommGroup X] (G : InvariantGroup X) (a b : X) : Prop :=
  ∃ c ∈ Submonoid.closure G.initialInvariants, b = a * c

/-- `InvDivides` is reflexive. -/
theorem InvDivides.refl {X : Type*} [CommGroup X] (G : InvariantGroup X) (a : X) :
    InvDivides G a a :=
  ⟨1, Submonoid.one_mem _, (mul_one a).symm⟩

/-- `InvDivides` is transitive. -/
theorem InvDivides.trans {X : Type*} [CommGroup X] {G : InvariantGroup X} {a b c : X}
    (hab : InvDivides G a b) (hbc : InvDivides G b c) : InvDivides G a c := by
  rcases hab with ⟨x, hx, rfl⟩
  rcases hbc with ⟨y, hy, rfl⟩
  exact ⟨x * y, Submonoid.mul_mem _ hx hy, mul_assoc a x y⟩

/-- Concrete prime-number invariant group on `ℚˣ` (`main.tex:465-473`), with initial invariants
given by the rational prime numbers. -/
def primeInvariantGroup : InvariantGroup ℚˣ where
  initialInvariants := { u : ℚˣ | ∃ p : ℕ, Nat.Prime p ∧ (u : ℚ) = p }

private theorem mem_closure_primeInvariantGroup_of_pos (k : ℕ) (hk : 0 < k) :
    Units.mk0 (k : ℚ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)) ∈
      Submonoid.closure primeInvariantGroup.initialInvariants := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : Units.mk0 ((1 : ℕ) : ℚ) (Nat.cast_ne_zero.mpr Nat.one_ne_zero) = 1 := by
        ext
        simp
      rw [h1]
      exact Submonoid.one_mem _
    · have hk_gt : 1 < k := by omega
      let p := Nat.minFac k
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ k := Nat.minFac_dvd k
      rcases hpdvd with ⟨q, hkq⟩
      have hqpos : 0 < q := by
        by_contra hq0
        have : q = 0 := by omega
        subst this
        omega
      have hqlt : q < k := by
        calc
          q < 2 * q := by omega
          _ ≤ p * q := Nat.mul_le_mul_right q hp.two_le
          _ = k := hkq.symm
      have hp_mem :
          Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero) ∈
            Submonoid.closure primeInvariantGroup.initialInvariants :=
        Submonoid.subset_closure ⟨p, hp, by simp⟩
      have hq_mem := ih q hqlt hqpos
      have hmul :
          Units.mk0 (k : ℚ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)) =
            Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero) *
              Units.mk0 (q : ℚ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hqpos)) := by
        ext
        simp [hkq]
      rw [hmul]
      exact Submonoid.mul_mem _ hp_mem hq_mem

private theorem exists_pos_nat_of_mem_closure_primeInvariantGroup {u : ℚˣ}
    (hu : u ∈ Submonoid.closure primeInvariantGroup.initialInvariants) :
    ∃ k : ℕ, 0 < k ∧ (u : ℚ) = k := by
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨p, hp, hxp⟩
    exact ⟨p, hp.pos, hxp⟩
  | one =>
    exact ⟨1, Nat.one_pos, by simp⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨kx, hkx, hxq⟩
    rcases ihy with ⟨ky, hky, hyq⟩
    exact ⟨kx * ky, Nat.mul_pos hkx hky, by simp [hxq, hyq]⟩

/-- In the prime invariant group on `ℚˣ`, `InvDivides` on positive integers coincides exactly with
ordinary natural-number divisibility `a ∣ b` (`main.tex:465-473`). -/
theorem primeInvariantGroup_divides_iff_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    InvDivides primeInvariantGroup
      (Units.mk0 (a : ℚ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)))
      (Units.mk0 (b : ℚ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb))) ↔ a ∣ b := by
  constructor
  · rintro ⟨c, hc, hmul⟩
    rcases exists_pos_nat_of_mem_closure_primeInvariantGroup hc with ⟨k, _, hck⟩
    have hq : (b : ℚ) = (a : ℚ) * (k : ℚ) := by
      have hval := congrArg Units.val hmul
      simpa [hck] using hval
    have hnat : b = a * k := by
      exact_mod_cast hq
    exact ⟨k, hnat⟩
  · rintro ⟨k, hbk⟩
    have hkpos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      omega
    refine ⟨Units.mk0 (k : ℚ) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkpos)),
      mem_closure_primeInvariantGroup_of_pos k hkpos, ?_⟩
    ext
    simp [hbk]

/-- The three structure tags $U$ (union), $N$ (intersection), and $P$ (primitive)
(Definition 2.19, `main.tex:477-479`). -/
inductive StructureSymbol : Type
  | union : StructureSymbol
  | intersection : StructureSymbol
  | primitive : StructureSymbol
  deriving DecidableEq

/-- A **structural invariant** $\chi_\varphi = (S, x)$ pairing a structure symbol
$S \in \{U, N, P\}$ with an invariant value $x \in \mathcal{X}$
(Definition 2.19, `main.tex:477-479`). -/
@[ext]
structure StructuralInvariant (X : Type*) : Type _ where
  /-- Structure tag $S \in \{U, N, P\}$. -/
  symbol : StructureSymbol
  /-- Invariant group element $x \in \mathcal{X}$. -/
  value : X
  deriving DecidableEq

/-- Intersection-type process lattice $\Lambda_N(x)$ (`main.tex:484-489`):
an $m \times 2$ lattice whose $i$-th row compares the key $x$ against `(fields i).1` via
`eqAction` and places the associated field value `(fields i).2` in the second column. -/
abbrev intersectionLattice {m : ℕ} (fields : Fin m → Action × Action) (x : Action) :
    ProcessLattice :=
  ProcessLattice.mk m 2 (Matrix.of (fun i j =>
    if j.val = 0 then .episodic (eqAction x (fields i).1) else (fields i).2))

/-- Selection theorem for intersection-type process lattices (`main.tex:481-491`):
if the lifted field keys are pairwise distinct and the $k$-th value succeeds upon inspection,
then inspecting $\Lambda_N(x)$ at $x = \text{key}_k$ selects and returns $(\omega^*, v_k)$. -/
theorem inspection_intersectionLattice {m : ℕ} (fields : Fin m → Action × Action)
    (hinj : Function.Injective (fun i => (fields i).1))
    (k : Fin m) (hval : reduction (fields k).2.inspect = .omegaStar) :
    (intersectionLattice fields (fields k).1).inspect = .succeed (fields k).2 := by
  let Λ := intersectionLattice fields (fields k).1
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have hcol0_lt : ∀ (i : Fin m), i.val < k.val →
      Λ.entryDecisions i ⟨0, Nat.zero_lt_two⟩ = .omega := by
    intro i hilt
    rw [ProcessLattice.entryDecisions_apply]
    change reduction (Action.episodic (eqAction (fields k).1 (fields i).1)).inspect = .omega
    have hne : (fields k).1 ≠ (fields i).1 := by
      intro heq
      have hki := hinj heq
      have : k.val = i.val := congrArg Fin.val hki
      omega
    have heq_omega : eqAction (fields k).1 (fields i).1 = .omega := by
      cases hres : eqAction (fields k).1 (fields i).1 with
      | omega => rfl
      | omegaStar => exact absurd ((eqAction_eq_omegaStar_iff _ _).mp hres) hne
    rw [heq_omega]
    simp
  have hcol0_at : Λ.entryDecisions k ⟨0, Nat.zero_lt_two⟩ = .omegaStar := by
    rw [ProcessLattice.entryDecisions_apply]
    change reduction (Action.episodic (eqAction (fields k).1 (fields k).1)).inspect = .omegaStar
    have heq : eqAction (fields k).1 (fields k).1 = .omegaStar :=
      (eqAction_eq_omegaStar_iff _ _).mpr rfl
    rw [heq]
    simp
  have hcol1_at : Λ.entryDecisions k ⟨1, Nat.one_lt_two⟩ = .omegaStar := by
    rw [ProcessLattice.entryDecisions_apply]
    exact hval
  have hwalk_from : ∀ (r : ℕ), r ≤ k.val → inspectWalk Λ.entryDecisions r 0 = (k.val, 2) := by
    intro r hr
    generalize hd : k.val - r = d
    induction d generalizing r with
    | zero =>
      have hrk : r = k.val := by omega
      subst hrk
      have hfin : (⟨k.val, k.isLt⟩ : Fin m) = k := rfl
      rw [inspectWalk_step_omegaStar Λ.entryDecisions k.isLt Nat.zero_lt_two hcol0_at,
        inspectWalk_step_omegaStar Λ.entryDecisions k.isLt Nat.one_lt_two hcol1_at,
        inspectWalk_of_ge_cols Λ.entryDecisions (le_refl 2)]
    | succ d ih =>
      have hrlt : r < m := by omega
      have hcur : Λ.entryDecisions ⟨r, hrlt⟩ ⟨0, Nat.zero_lt_two⟩ = .omega :=
        hcol0_lt ⟨r, hrlt⟩ (by change r < k.val; omega)
      rw [inspectWalk_step_omega Λ.entryDecisions hrlt Nat.zero_lt_two hcur]
      exact ih (r + 1) (by omega) (by omega)
  have hwalk : inspectWalk Λ.entryDecisions 0 0 = (k.val, 2) := hwalk_from 0 (Nat.zero_le k.val)
  have hfail : Λ.failureCount = k.val := by
    rw [ProcessLattice.failureCount_eq_fst, hwalk]
  have hsucc : Λ.successCount = 2 := by
    rw [ProcessLattice.successCount_eq_snd, hwalk]
  change Λ.inspect = .succeed (fields k).2
  rw [ProcessLattice.inspect_of_nonempty (Nat.ne_of_gt hm) (Nat.succ_ne_zero 1)]
  have hterm : Λ.successCount = Λ.cols ∧ Λ.failureCount < Λ.rows :=
    ⟨hsucc, by change Λ.failureCount < m; omega⟩
  split_ifs
  congr 1
  change (fields ⟨Λ.failureCount, _⟩).2 = (fields k).2
  exact congrArg (fun i => (fields i).2) (Fin.ext hfail)

/-- Union-type process lattice $\Lambda_U = (\chi_T\;\chi_V\;v)$ (`main.tex:496-499`). -/
abbrev unionLattice (totalInv variantInv val : Action) : ProcessLattice :=
  ProcessLattice.row 3 (fun j =>
    match j.val with
    | 0 => totalInv
    | 1 => variantInv
    | _ => val)

/-- Inspection of a union-type process lattice returns $(\omega^*, v)$ whenever the total
invariant, variant invariant, and payload all succeed upon inspection. -/
theorem inspection_unionLattice {totalInv variantInv val : Action}
    (htot : reduction totalInv.inspect = .omegaStar)
    (hvar : reduction variantInv.inspect = .omegaStar)
    (hval : reduction val.inspect = .omegaStar) :
    (unionLattice totalInv variantInv val).inspect = .succeed val := by
  let Λ := unionLattice totalInv variantInv val
  have hdec : ∀ j : Fin 3, 0 ≤ j.val → Λ.entryDecisions ⟨0, Nat.one_pos⟩ j = .omegaStar := by
    intro j _
    rw [ProcessLattice.entryDecisions_apply]
    change reduction (match j.val with | 0 => totalInv | 1 => variantInv | _ => val).inspect =
      .omegaStar
    rcases j with ⟨v, hv⟩
    match v, hv with
    | 0, _ => exact htot
    | 1, _ => exact hvar
    | 2, _ => exact hval
  have hwalk := inspectWalk_row_all_omegaStar Λ.entryDecisions 0 (Nat.zero_le 3) hdec
  have hfail : Λ.failureCount = 0 := by
    rw [ProcessLattice.failureCount_eq_fst, hwalk]
  have hsucc : Λ.successCount = 3 := by
    rw [ProcessLattice.successCount_eq_snd, hwalk]
  change Λ.inspect = .succeed val
  rw [ProcessLattice.inspect_of_nonempty Nat.one_ne_zero (Nat.succ_ne_zero 2)]
  have hterm : Λ.successCount = Λ.cols ∧ Λ.failureCount < Λ.rows :=
    ⟨hsucc, by change Λ.failureCount < 1; omega⟩
  split_ifs
  rfl

end Papers.arxiv_2412_07939

end
