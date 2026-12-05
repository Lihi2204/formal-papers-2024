module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Is Peirce's reduction
   thesis gerrymandered?", arXiv:2406.14058v1, https://arxiv.org/abs/2406.14058v1, DOI:
   https://doi.org/10.2979/csp.2022.a886447. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.FinCases

/-!
# Relations, Pluridentities, Hypostatic Abstraction, and Degeneracy

This module formalizes the foundational relational algebra of Sergiy Koshkin's
*"Is Peirce's reduction thesis gerrymandered?"* (`arXiv:2406.14058v1`, Sections 1–4 and 6–8):

1. **Relations and pluridentities (`Relation`, `pluridentity`, `deltaMonad`)**: `n`-ary
   relations on an arbitrary universe-polymorphic domain `D`, the `n`-adic pluridentity
   `I_n(x₁, …, xₙ) ↔ ∀ i j, x i = x j`, delta-function monads `δ_a(x) ↔ a = x 0`, and
   Herzberger's valency rule `κ = μ + ν - 2λ` together with relational bonding (`bondRel`).
2. **Teridentity reductions and multi-identification**: reduction of `I_1`, `I_2`, and `I_n`
   (`n ≥ 3`) to `I_3`, simulation of triple junctions via `I_3`, and the multi-identification
   identity `\eqref{multiidn}`.
3. **Small relations and hypostatic abstraction**: cardinality condition `#(Subtype R) ≤ #D`,
   automatic smallness of all relations on infinite domains and of all pluridentities on any
   domain, and the hypostatic abstraction decompositions `\eqref{sell}`, `\eqref{give}`,
   `\eqref{hypred}`, and `\eqref{pairred}`.
4. **Multiplicative and additive degeneracy**: Cartesian product and Cartesian sum
   factorizations over nontrivial bipartitions of `Fin n`, non-degeneracy of `I_n` (`n ≥ 2`)
   and `¬ I_3`, negation of Cartesian products, and distributivity `\eqref{disE}`.

## Main declarations

- `Papers.arxiv_2406_14058.Relation`: type of `n`-ary relations `(Fin n → D) → Prop`.
- `Papers.arxiv_2406_14058.pluridentity`: `n`-adic identity relation `I_n`.
- `Papers.arxiv_2406_14058.deltaMonad`: delta-function monad `δ_a(x) ↔ a = x 0`.
- `Papers.arxiv_2406_14058.bondRel`: Herzberger's relational bonding along `lam` places.
- `Papers.arxiv_2406_14058.valency_rule_bound`: Herzberger's valency rule for dyads.
- `Papers.arxiv_2406_14058.multiid_eq`: multi-identification via `I_{n+1}` (`\eqref{multiidn}`).
- `Papers.arxiv_2406_14058.IsSmallRelation`: cardinality bound `#(Subtype R) ≤ #D`.
- `Papers.arxiv_2406_14058.hypostatic_abstraction_exists`: dyadic hypostatic abstraction
  `\eqref{hypred}` for small relations.
- `Papers.arxiv_2406_14058.tetrad_hypostatic_reduction`: reduction of a small tetrad to two
  triads (`\eqref{sell}`).
- `Papers.arxiv_2406_14058.kempe_triple_junction`: triple-junction decomposition of a small
  triad into three dyads (`\eqref{give}`).
- `Papers.arxiv_2406_14058.IsDegenerate`, `Papers.arxiv_2406_14058.IsAdditivelyDegenerate`:
  multiplicative and additive degeneracy over nontrivial bipartitions.
- `Papers.arxiv_2406_14058.not_isDegenerate_pluridentity`: non-degeneracy of `I_n` (`n ≥ 2`)
  when `Nontrivial D`.

## Source correspondence

- `main.tex` (`arXiv:2406.14058v1`):
  - Section 1: `tetrad_hypostatic_reduction`,
    `kempe_triple_junction`.
  - Section 2 (valency rule): `bondRel`, `valency_rule_bound`, `valency_rule_triad_step`.
  - Section 3:
    `pluridentity`, `teridentity_iff_binidentity`, `binidentity_eq_exists_teridentity`,
    `monoidentity_eq_exists_teridentity`, `pluridentity_succ_eq_bond_teridentity`,
    `triple_junction_via_teridentity`, `multiid_eq`, `hypostatic_abstraction_exists`,
    `pairing_reduction`.
  - Section 4 (single-place quantification via `I_1`): `exists_dyad_eq_bond_monoidentity`.
  - Section 5–6: `IsSmallRelation`,
    `IsSmallRelation.of_infinite`, `isSmallRelation_pluridentity`, `IsDegenerate`,
    `not_isDegenerate_pluridentity`.
  - Section 7–8: `IsAdditivelyDegenerate`,
    `not_isDegenerate_neg_pluridentity`, `isAdditivelyDegenerate_not_and_monads`,
    `not_isDegenerate_not_and_monads`, `exists_or_distrib`, `deltaMonad`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_14058

universe u

/-- An `n`-ary relation (or predicate) on a domain `D`. -/
abbrev Relation (D : Type u) (n : ℕ) : Type u :=
  (Fin n → D) → Prop

/-- The `n`-adic pluridentity relation `I_n(x₁, …, xₙ)`, true iff all `n` coordinates agree. -/
def pluridentity (D : Type u) (n : ℕ) : Relation D n :=
  fun x ↦ ∀ i j : Fin n, x i = x j

theorem pluridentity_def (D : Type u) (n : ℕ) (x : Fin n → D) :
    pluridentity D n x ↔ ∀ i j : Fin n, x i = x j :=
  Iff.rfl

@[simp]
theorem pluridentity_zero (D : Type u) (x : Fin 0 → D) : pluridentity D 0 x :=
  fun i ↦ Fin.elim0 i

@[simp]
theorem pluridentity_one (D : Type u) (x : Fin 1 → D) : pluridentity D 1 x :=
  fun i j ↦ by rw [Subsingleton.elim i j]

@[simp]
theorem pluridentity_two_iff {D : Type u} (x y : D) :
    pluridentity D 2 ![x, y] ↔ x = y := by
  constructor
  · intro h
    simpa using h 0 1
  · rintro rfl i j
    fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem pluridentity_three_iff {D : Type u} (x y z : D) :
    pluridentity D 3 ![x, y, z] ↔ x = y ∧ y = z := by
  constructor
  · intro h
    exact ⟨by simpa using h 0 1, by simpa using h 1 2⟩
  · rintro ⟨rfl, rfl⟩ i j
    fin_cases i <;> fin_cases j <;> rfl

/-- The delta-function monad `δ_a(x) := I_2(a, x)` picking out the constant `a : D`. -/
def deltaMonad {D : Type u} (a : D) : Relation D 1 :=
  fun x ↦ pluridentity D 2 ![a, x 0]

theorem deltaMonad_def {D : Type u} (a : D) (x : Fin 1 → D) :
    deltaMonad a x ↔ pluridentity D 2 ![a, x 0] :=
  Iff.rfl

@[simp]
theorem deltaMonad_apply {D : Type u} (a : D) (x : Fin 1 → D) :
    deltaMonad a x ↔ a = x 0 :=
  pluridentity_two_iff a (x 0)

/-! ### Herzberger's valency rule, relational bonding, and teridentity identities -/

/-- Herzberger's relational bonding (relative product / join, Section 2): given a `(μ' + lam)`-ary
relation `R` and a `(lam + ν')`-ary relation `S`, bonding their `lam` shared places produces a
`(μ' + ν')`-ary relation `∃ t : Fin lam → D, R (Fin.append x t) ∧ S (Fin.append t y)`.
Here `μ = μ' + lam` and `ν = lam + ν'`, so the resulting valency is `μ' + ν' = μ + ν - 2 * lam`. -/
def bondRel {D : Type u} {μ' ν' lam : ℕ}
    (R : Relation D (μ' + lam)) (S : Relation D (lam + ν')) : Relation D (μ' + ν') :=
  fun z ↦ ∃ t : Fin lam → D,
    R (Fin.append (fun i : Fin μ' ↦ z (Fin.castAdd ν' i)) t) ∧
    S (Fin.append t (fun j : Fin ν' ↦ z (Fin.natAdd μ' j)))

theorem bondRel_def {D : Type u} {μ' ν' lam : ℕ}
    (R : Relation D (μ' + lam)) (S : Relation D (lam + ν')) (z : Fin (μ' + ν') → D) :
    bondRel R S z ↔
      ∃ t : Fin lam → D,
        R (Fin.append (fun i : Fin μ' ↦ z (Fin.castAdd ν' i)) t) ∧
        S (Fin.append t (fun j : Fin ν' ↦ z (Fin.natAdd μ' j))) :=
  Iff.rfl

/-- Herzberger's valency rule: bonding two predicates of valencies `μ` and `ν` along `lam ≥ 1`
pairs of places (`lam ≤ μ`, `lam ≤ ν`) satisfies `2 * lam ≤ μ + ν` (non-truncating valency
`κ = μ + ν - 2 * lam`) and `μ + ν - 2 * lam ≤ 2` whenever `μ ≤ 2` and `ν ≤ 2`. -/
theorem valency_rule_bound {μ ν lam : ℕ} (hμ : μ ≤ 2) (hν : ν ≤ 2) (hlam : 1 ≤ lam)
    (hlam_μ : lam ≤ μ) (hlam_ν : lam ≤ ν) :
    2 * lam ≤ μ + ν ∧ μ + ν - 2 * lam ≤ 2 := by
  omega

/-- Bonding a triad (`μ = 3`) with an `n`-ad (`ν = n`) along `lam = 1` pair yields an `(n + 1)`-ad.
-/
theorem valency_rule_triad_step {n : ℕ} (hn : 1 ≤ n) : 3 + n - 2 * 1 = n + 1 := by
  omega

/-- Teridentity expressed via binidentity: `I_3(x, y, z) ↔ I_2(x, y) ∧ I_2(y, z)`. -/
theorem teridentity_iff_binidentity {D : Type u} (x y z : D) :
    pluridentity D 3 ![x, y, z] ↔ pluridentity D 2 ![x, y] ∧ pluridentity D 2 ![y, z] := by
  simp

/-- Binidentity obtained from teridentity by bonding one loose end:
`I_2(x, y) ↔ ∃ z, I_3(x, y, z)`. -/
theorem binidentity_eq_exists_teridentity {D : Type u} (x y : D) :
    pluridentity D 2 ![x, y] ↔ ∃ z : D, pluridentity D 3 ![x, y, z] := by
  simp only [pluridentity_two_iff, pluridentity_three_iff]
  exact ⟨fun h ↦ ⟨y, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩

/-- Self-identity monad `I_1` obtained from teridentity by self-bonding two loose ends:
`I_1(x) ↔ ∃ z, I_3(x, z, z)`. -/
theorem monoidentity_eq_exists_teridentity {D : Type u} (x : D) :
    pluridentity D 1 ![x] ↔ ∃ z : D, pluridentity D 3 ![x, z, z] := by
  simp only [pluridentity_one, pluridentity_three_iff, true_iff]
  exact ⟨x, ⟨rfl, trivial⟩⟩

/-- Single-place existential quantification expressed via bonding with the self-identity monad
`I_1`: `∃ x, P(x, y) ↔ ∃ x, I_1(x) ∧ P(x, y)`. -/
theorem exists_dyad_eq_bond_monoidentity {D : Type u} (P : Relation D 2) (y : D) :
    (∃ x : D, P ![x, y]) ↔ ∃ x : D, pluridentity D 1 ![x] ∧ P ![x, y] := by
  simp only [pluridentity_one, true_and]

/-- Simulating a triple junction via teridentity `I_3`:
`∃ t, G'(x, t) ∧ G''(y, t) ∧ G'''(z, t) ↔
  ∃ t₁ t₂ t₃, I_3(t₁, t₂, t₃) ∧ G'(x, t₁) ∧ G''(y, t₂) ∧ G'''(z, t₃)`. -/
theorem triple_junction_via_teridentity {D : Type u}
    (G' G'' G''' : Relation D 2) (x y z : D) :
    (∃ t : D, G' ![x, t] ∧ G'' ![y, t] ∧ G''' ![z, t]) ↔
      ∃ t₁ t₂ t₃ : D,
        pluridentity D 3 ![t₁, t₂, t₃] ∧ G' ![x, t₁] ∧ G'' ![y, t₂] ∧ G''' ![z, t₃] := by
  simp only [pluridentity_three_iff]
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t, t, t, ⟨rfl, rfl⟩, h1, h2, h3⟩
  · rintro ⟨t₁, t₂, t₃, ⟨rfl, rfl⟩, h1, h2, h3⟩
    exact ⟨t₁, h1, h2, h3⟩

/-- Inductive decomposition of `(n + 2)`-identity into `(n + 1)`-identity and teridentity `I_3`
via a single bond:
`I_{n+2}(x_0, …, x_{n+1}) ↔ ∃ t, I_{n+1}(x_0, …, x_{n-1}, t) ∧ I_3(t, x_n, x_{n+1})`. -/
theorem pluridentity_succ_eq_bond_teridentity {D : Type u} (n : ℕ) (x : Fin (n + 2) → D) :
    pluridentity D (n + 2) x ↔
      ∃ t : D,
        pluridentity D (n + 1) (Fin.snoc (fun i : Fin n ↦ x i.castSucc.castSucc) t) ∧
          pluridentity D 3 ![t, x (Fin.last n).castSucc, x (Fin.last (n + 1))] := by
  constructor
  · intro h
    refine ⟨x (Fin.last (n + 1)), ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · rfl
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact h _ _
      · simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact h _ _
      · simp only [Fin.snoc_castSucc]
        exact h _ _
    · simp only [pluridentity_three_iff]
      exact ⟨h _ _, (h _ _).symm⟩
  · rintro ⟨t, h1, h2⟩
    simp only [pluridentity_three_iff] at h2
    obtain ⟨ht1, ht2⟩ := h2
    have hconst : ∀ i : Fin (n + 2), x i = x (Fin.last (n + 1)) := by
      intro i
      refine Fin.lastCases rfl (fun i' ↦ ?_) i
      refine Fin.lastCases ht2 (fun i'' ↦ ?_) i'
      have hi := h1 i''.castSucc (Fin.last n)
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hi
      exact (hi.trans ht1).trans ht2
    intro i j
    rw [hconst i, hconst j]

/-- Existential projection of `(n + 2)`-identity yields `(n + 1)`-identity:
`∃ t, I_{n+2}(t, t_1, …, t_{n+1}) ↔ I_{n+1}(t_1, …, t_{n+1})`. -/
theorem exists_pluridentity_succ {D : Type u} (n : ℕ) (x : Fin (n + 1) → D) :
    (∃ t : D, pluridentity D (n + 2) (Fin.cons t x)) ↔ pluridentity D (n + 1) x := by
  constructor
  · rintro ⟨t, ht⟩ i j
    simpa using ht i.succ j.succ
  · intro hx
    refine ⟨x 0, fun i j ↦ ?_⟩
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rfl
    · simpa using hx 0 j'
    · simpa using hx i' 0
    · simpa using hx i' j'

/-- Multi-identification via `(n + 1)`-identity:
`∃ t_1 … ∃ t_n, I_{n+1}(t, t_1, …, t_n) ∧ ⋀_i R^{(i)}(t_i, x_i) ↔ ⋀_i R^{(i)}(t, x_i)`. -/
theorem multiid_eq {D : Type u} (n : ℕ) (R : Fin n → Relation D 2) (t : D) (x : Fin n → D) :
    (∃ y : Fin n → D,
      pluridentity D (n + 1) (Fin.cons t y) ∧ ∀ i : Fin n, R i ![y i, x i]) ↔
      ∀ i : Fin n, R i ![t, x i] := by
  constructor
  · rintro ⟨y, hy, hR⟩ i
    have hti : t = y i := by simpa using hy 0 i.succ
    rw [hti]
    exact hR i
  · intro hR
    refine ⟨fun _ ↦ t, fun i j ↦ ?_, fun i ↦ hR i⟩
    refine Fin.cases ?_ (fun _ ↦ ?_) i <;> refine Fin.cases ?_ (fun _ ↦ ?_) j <;> rfl

/-! ### Small relations and hypostatic abstraction -/

/-- A relation `R` on `D` is *small* if it has no more tuples than elements in `D`. -/
def IsSmallRelation {D : Type u} {n : ℕ} (R : Relation D n) : Prop :=
  Cardinal.mk {x : Fin n → D // R x} ≤ Cardinal.mk D

theorem isSmallRelation_def {D : Type u} {n : ℕ} (R : Relation D n) :
    IsSmallRelation R ↔ Cardinal.mk {x : Fin n → D // R x} ≤ Cardinal.mk D :=
  Iff.rfl

/-- Every `n`-ary relation on an infinite domain `D` is small. -/
theorem IsSmallRelation.of_infinite {D : Type u} [Infinite D] {n : ℕ} (R : Relation D n) :
    IsSmallRelation R := by
  rw [isSmallRelation_def]
  calc
    Cardinal.mk {x : Fin n → D // R x} ≤ Cardinal.mk (Fin n → D) :=
      Cardinal.mk_subtype_le R
    _ = Cardinal.mk D ^ (n : Cardinal) := by simp
    _ ≤ Cardinal.mk D := by
      cases n with
      | zero =>
        simp only [Nat.cast_zero, Cardinal.power_zero]
        exact (Cardinal.one_lt_aleph0.trans_le (Cardinal.aleph0_le_mk D)).le
      | succ m =>
        exact (Cardinal.power_nat_eq (Cardinal.aleph0_le_mk D) (Nat.succ_pos m)).le

/-- Every positive-arity pluridentity `I_{n+1}` is small on any domain `D`. -/
theorem isSmallRelation_pluridentity (D : Type u) (n : ℕ) :
    IsSmallRelation (pluridentity D (n + 1)) := by
  rw [isSmallRelation_def, Cardinal.le_def]
  refine ⟨⟨fun u ↦ u.1 0, fun u v huv ↦ ?_⟩⟩
  ext i
  rw [u.2 i 0, v.2 i 0]
  exact huv

/-- Hypostatic abstraction of a small `(n + 1)`-ary relation via `(n + 1)`-identity and `n + 1`
dyads. -/
theorem hypostatic_abstraction_exists {D : Type u} {n : ℕ} {R : Relation D (n + 1)}
    (hsmall : IsSmallRelation R) :
    ∃ R' : Fin (n + 1) → Relation D 2,
      (∀ x : Fin (n + 1) → D, R x ↔ ∃ t : D, ∀ i : Fin (n + 1), R' i ![t, x i]) ∧
      (∀ x : Fin (n + 1) → D, R x ↔
        ∃ y : Fin (n + 1) → D, pluridentity D (n + 1) y ∧ ∀ i : Fin (n + 1), R' i ![y i, x i]) := by
  rw [isSmallRelation_def, Cardinal.le_def] at hsmall
  obtain ⟨f⟩ := hsmall
  let R' : Fin (n + 1) → Relation D 2 :=
    fun i p ↦ ∃ u : {x : Fin (n + 1) → D // R x}, f u = p 0 ∧ u.1 i = p 1
  have h1 : ∀ x : Fin (n + 1) → D, R x ↔ ∃ t : D, ∀ i : Fin (n + 1), R' i ![t, x i] := by
    intro x
    constructor
    · intro hx
      refine ⟨f ⟨x, hx⟩, fun i ↦ ⟨⟨x, hx⟩, rfl, rfl⟩⟩
    · rintro ⟨t, ht⟩
      obtain ⟨u, hfu, _⟩ := ht 0
      simp only [Matrix.cons_val_zero] at hfu
      have heq : u.1 = x := by
        ext i
        obtain ⟨ui, hfui, hui⟩ := ht i
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hfui hui
        have hsame : ui = u := f.injective (hfui.trans hfu.symm)
        rw [← hui, hsame]
      exact heq ▸ u.2
  refine ⟨R', h1, fun x ↦ (h1 x).trans ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨fun _ ↦ t, fun _ _ ↦ rfl, ht⟩
  · rintro ⟨y, hy, hRy⟩
    refine ⟨y 0, fun i ↦ ?_⟩
    have hyi : y i = y 0 := hy i 0
    simpa [hyi] using hRy i

/-- Tetrad hypostatic reduction: any small tetrad `S(A, B, C, D)` reduces to two triads
`S'(A, C, x)` and `S''(x, B, D)`. -/
theorem tetrad_hypostatic_reduction {D : Type u} {S : Relation D 4}
    (hsmall : IsSmallRelation S) :
    ∃ (S' S'' : Relation D 3),
      ∀ a b c d : D, S ![a, b, c, d] ↔ ∃ x : D, S' ![a, c, x] ∧ S'' ![x, b, d] := by
  rw [isSmallRelation_def, Cardinal.le_def] at hsmall
  obtain ⟨f⟩ := hsmall
  let S' : Relation D 3 := fun p ↦ ∃ u : {x : Fin 4 → D // S x},
    f u = p 2 ∧ u.1 0 = p 0 ∧ u.1 2 = p 1
  let S'' : Relation D 3 := fun p ↦ ∃ u : {x : Fin 4 → D // S x},
    f u = p 0 ∧ u.1 1 = p 1 ∧ u.1 3 = p 2
  refine ⟨S', S'', fun a b c d ↦ ?_⟩
  constructor
  · intro hS
    refine ⟨f ⟨![a, b, c, d], hS⟩, ⟨⟨![a, b, c, d], hS⟩, rfl, rfl, rfl⟩,
      ⟨⟨![a, b, c, d], hS⟩, rfl, rfl, rfl⟩⟩
  · rintro ⟨x, ⟨u, hfu, hu0, hu2⟩, ⟨v, hfv, hv1, hv3⟩⟩
    have huv : v = u := f.injective (hfv.trans hfu.symm)
    subst huv
    have heq : v.1 = ![a, b, c, d] := by
      ext i
      fin_cases i <;> assumption
    exact heq ▸ v.2

/-- Kempe's triple-junction reduction: any small triad `G(A, B, C)` can be decomposed via an
unexplicated triple junction of three dyads `G'`, `G''`, `G'''`. -/
theorem kempe_triple_junction {D : Type u} {G : Relation D 3}
    (hsmall : IsSmallRelation G) :
    ∃ (G' G'' G''' : Relation D 2),
      ∀ a b c : D, G ![a, b, c] ↔ ∃ x : D, G' ![x, a] ∧ G'' ![x, b] ∧ G''' ![x, c] := by
  obtain ⟨R', h1, _⟩ := hypostatic_abstraction_exists hsmall
  refine ⟨R' 0, R' 1, R' 2, fun a b c ↦ (h1 ![a, b, c]).trans ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hx 0, hx 1, hx 2⟩
  · rintro ⟨x, h0, h1', h2⟩
    refine ⟨x, fun i ↦ ?_⟩
    fin_cases i <;> assumption

/-- Domain-extension hypostatic abstraction: for *any* `(n + 1)`-ary relation `R` on `D` (without
smallness), extending `D` by its tuple elements `D' := D ⊕ Subtype R` produces dyads `R' i` on `D'`
reducing `R` via `(n + 1)`-identity `I_{n+1}`. -/
theorem hypostatic_abstraction_domain_extension {D : Type u} {n : ℕ} (R : Relation D (n + 1)) :
    ∃ R' : Fin (n + 1) → Relation (D ⊕ {x : Fin (n + 1) → D // R x}) 2,
      (∀ x : Fin (n + 1) → D,
        R x ↔ ∃ t : D ⊕ {x : Fin (n + 1) → D // R x},
          ∀ i : Fin (n + 1), R' i ![t, Sum.inl (x i)]) ∧
      (∀ x : Fin (n + 1) → D,
        R x ↔ ∃ y : Fin (n + 1) → D ⊕ {x : Fin (n + 1) → D // R x},
          pluridentity (D ⊕ {x : Fin (n + 1) → D // R x}) (n + 1) y ∧
          ∀ i : Fin (n + 1), R' i ![y i, Sum.inl (x i)]) := by
  let R' : Fin (n + 1) → Relation (D ⊕ {x : Fin (n + 1) → D // R x}) 2 :=
    fun i p ↦ ∃ u : {x : Fin (n + 1) → D // R x}, p 0 = Sum.inr u ∧ p 1 = Sum.inl (u.1 i)
  have h1 : ∀ x : Fin (n + 1) → D,
      R x ↔ ∃ t : D ⊕ {x : Fin (n + 1) → D // R x},
        ∀ i : Fin (n + 1), R' i ![t, Sum.inl (x i)] := by
    intro x
    constructor
    · intro hx
      exact ⟨Sum.inr ⟨x, hx⟩, fun i ↦ ⟨⟨x, hx⟩, rfl, rfl⟩⟩
    · rintro ⟨t, ht⟩
      obtain ⟨u, htu, _⟩ := ht 0
      simp only [Matrix.cons_val_zero] at htu
      subst htu
      have heq : u.1 = x := by
        ext i
        obtain ⟨ui, h1', h2'⟩ := ht i
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Sum.inr.injEq, Sum.inl.injEq] at h1' h2'
        subst h1'
        exact h2'.symm
      exact heq ▸ u.2
  refine ⟨R', h1, fun x ↦ (h1 x).trans ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨fun _ ↦ t, fun _ _ ↦ rfl, ht⟩
  · rintro ⟨y, hy, hRy⟩
    refine ⟨y 0, fun i ↦ ?_⟩
    have hyi : y i = y 0 := hy i 0
    simpa [hyi] using hRy i

/-- Set-theoretic pairing reduction of a triad: using pairs `D × D`, any triad `R(x_1, x_2, x_3)`
factors as `∃ t : D × D, R^{(1)}(t, x_1) ∧ R^{(2)}(t, x_2) ∧ Rhat(t, x_3)`. -/
theorem pairing_reduction {D : Type u} (R : Relation D 3) :
    ∃ (R₁ R₂ R₃ : (D × D) → D → Prop),
      ∀ x₁ x₂ x₃ : D,
        R ![x₁, x₂, x₃] ↔ ∃ t : D × D, R₁ t x₁ ∧ R₂ t x₂ ∧ R₃ t x₃ := by
  refine ⟨fun t x ↦ t.1 = x, fun t x ↦ t.2 = x, fun t x ↦ R ![t.1, t.2, x], fun x₁ x₂ x₃ ↦ ?_⟩
  constructor
  · intro hR
    exact ⟨(x₁, x₂), rfl, rfl, hR⟩
  · rintro ⟨⟨t₁, t₂⟩, rfl, rfl, hR⟩
    exact hR

/-! ### Multiplicative and additive degeneracy -/

/-- A nontrivial bipartition of `Fin n` into two nonempty complementary subsets `A` and `B`. -/
structure NontrivialBipartition (n : ℕ) where
  /-- Left cluster of variable indices. -/
  left : Finset (Fin n)
  /-- Right cluster of variable indices. -/
  right : Finset (Fin n)
  /-- Left cluster is nonempty. -/
  left_nonempty : left.Nonempty
  /-- Right cluster is nonempty. -/
  right_nonempty : right.Nonempty
  /-- Clusters are disjoint. -/
  disjoint : Disjoint left right
  /-- Clusters cover `Fin n`. -/
  union_eq : left ∪ right = Finset.univ

/-- Any nontrivial bipartition of `Fin n` forces `2 ≤ n`. -/
theorem NontrivialBipartition.two_le {n : ℕ} (bp : NontrivialBipartition n) : 2 ≤ n := by
  have hcard : (bp.left ∪ bp.right).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint bp.disjoint, Finset.card_univ, Fintype.card_fin] at hcard
  have h1 := bp.left_nonempty.card_pos
  have h2 := bp.right_nonempty.card_pos
  omega

/-- An `n`-ary relation `R` is *multiplicatively degenerate* (or simply *degenerate*) if it factors
as a Cartesian product `P(x|_A) ∧ Q(x|_B)` over some nontrivial bipartition `(A, B)` of `Fin n`. -/
def IsDegenerate {D : Type u} {n : ℕ} (R : Relation D n) : Prop :=
  ∃ (bp : NontrivialBipartition n) (P : (bp.left → D) → Prop) (Q : (bp.right → D) → Prop),
    ∀ x : Fin n → D, R x ↔ P (fun i ↦ x i.1) ∧ Q (fun j ↦ x j.1)

theorem isDegenerate_def {D : Type u} {n : ℕ} (R : Relation D n) :
    IsDegenerate R ↔
      ∃ (bp : NontrivialBipartition n) (P : (bp.left → D) → Prop) (Q : (bp.right → D) → Prop),
        ∀ x : Fin n → D, R x ↔ P (fun i ↦ x i.1) ∧ Q (fun j ↦ x j.1) :=
  Iff.rfl

/-- An `n`-ary relation `R` is *additively degenerate* if it splits as a Cartesian sum
`P(x|_A) ∨ Q(x|_B)` over some nontrivial bipartition `(A, B)` of `Fin n`. -/
def IsAdditivelyDegenerate {D : Type u} {n : ℕ} (R : Relation D n) : Prop :=
  ∃ (bp : NontrivialBipartition n) (P : (bp.left → D) → Prop) (Q : (bp.right → D) → Prop),
    ∀ x : Fin n → D, R x ↔ P (fun i ↦ x i.1) ∨ Q (fun j ↦ x j.1)

theorem isAdditivelyDegenerate_def {D : Type u} {n : ℕ} (R : Relation D n) :
    IsAdditivelyDegenerate R ↔
      ∃ (bp : NontrivialBipartition n) (P : (bp.left → D) → Prop) (Q : (bp.right → D) → Prop),
        ∀ x : Fin n → D, R x ↔ P (fun i ↦ x i.1) ∨ Q (fun j ↦ x j.1) :=
  Iff.rfl

/-- On any domain `D` with at least two distinct elements (`Nontrivial D`), every pluridentity
`I_n` is multiplicatively non-degenerate (vacuously for `n < 2`, and by coordinate mixing for
`n ≥ 2`). -/
theorem not_isDegenerate_pluridentity {D : Type u} [Nontrivial D] {n : ℕ} :
    ¬ IsDegenerate (pluridentity D n) := by
  rintro ⟨bp, P, Q, hPQ⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne D
  obtain ⟨i₀, hi₀⟩ := bp.left_nonempty
  obtain ⟨j₀, hj₀⟩ := bp.right_nonempty
  have ha : pluridentity D n (fun _ ↦ a) := fun _ _ ↦ rfl
  have hb : pluridentity D n (fun _ ↦ b) := fun _ _ ↦ rfl
  have hP : P (fun _ ↦ a) := ((hPQ (fun _ ↦ a)).mp ha).1
  have hQ : Q (fun _ ↦ b) := ((hPQ (fun _ ↦ b)).mp hb).2
  classical
  let z : Fin n → D := fun k ↦ if k ∈ bp.left then a else b
  have hzL : (fun i : bp.left ↦ z i.1) = fun _ ↦ a := by
    ext i
    simp [z, i.2]
  have hzR : (fun j : bp.right ↦ z j.1) = fun _ ↦ b := by
    ext j
    have hjnot : j.1 ∉ bp.left := Finset.disjoint_right.mp bp.disjoint j.2
    simp [z, hjnot]
  have hz : pluridentity D n z := (hPQ z).mpr ⟨hzL ▸ hP, hzR ▸ hQ⟩
  have h01 : z i₀ = z j₀ := hz i₀ j₀
  have hj₀not : j₀ ∉ bp.left := Finset.disjoint_right.mp bp.disjoint hj₀
  simp only [z, hi₀, hj₀not, ↓reduceIte] at h01
  exact hab h01

/-- Distributivity of existential quantification over disjunction:
`∃ t₁, P(x, t₁) ∨ ∃ t₂, Q(t₂, y) ↔ ∃ t, P(x, t) ∨ Q(t, y)`. -/
theorem exists_or_distrib {D : Type u} (P Q : Relation D 2) (x y : D) :
    ((∃ t₁ : D, P ![x, t₁]) ∨ ∃ t₂ : D, Q ![t₂, y]) ↔
      ∃ t : D, P ![x, t] ∨ Q ![t, y] := by
  constructor
  · rintro (⟨t₁, hP⟩ | ⟨t₂, hQ⟩)
    · exact ⟨t₁, Or.inl hP⟩
    · exact ⟨t₂, Or.inr hQ⟩
  · rintro ⟨t, hP | hQ⟩
    · exact Or.inl ⟨t, hP⟩
    · exact Or.inr ⟨t, hQ⟩

/-- Negation of a Cartesian product of three non-trivial monads `¬(P(x) ∧ Q(y) ∧ R(z))` is
additively degenerate (`¬ P(x) ∨ ¬ Q(y) ∨ ¬ R(z)`). -/
theorem isAdditivelyDegenerate_not_and_monads {D : Type u} (P Q R : D → Prop) :
    IsAdditivelyDegenerate (fun x : Fin 3 → D ↦ ¬ (P (x 0) ∧ Q (x 1) ∧ R (x 2))) := by
  refine ⟨⟨{0}, {1, 2}, ⟨0, by simp⟩, ⟨1, by simp⟩, by decide, by decide⟩,
    fun u ↦ ¬ P (u ⟨0, by simp⟩),
    fun v ↦ ¬ Q (v ⟨1, by simp⟩) ∨ ¬ R (v ⟨2, by simp⟩),
    fun x ↦ ?_⟩
  simp only [not_and_or]

/-- Negation of a Cartesian product of three non-trivial monads `¬(P(x) ∧ Q(y) ∧ R(z))` is
multiplicatively non-degenerate whenever each monad is both satisfiable and falsifiable. -/
theorem not_isDegenerate_not_and_monads {D : Type u} {P Q R : D → Prop}
    (hPt : ∃ a, P a) (hPf : ∃ a, ¬ P a)
    (hQt : ∃ b, Q b) (hQf : ∃ b, ¬ Q b)
    (hRt : ∃ c, R c) (hRf : ∃ c, ¬ R c) :
    ¬ IsDegenerate (fun x : Fin 3 → D ↦ ¬ (P (x 0) ∧ Q (x 1) ∧ R (x 2))) := by
  rintro ⟨bp, A, B, hAB⟩
  obtain ⟨a₁, ha₁⟩ := hPt
  obtain ⟨a₀, ha₀⟩ := hPf
  obtain ⟨b₁, hb₁⟩ := hQt
  obtain ⟨b₀, hb₀⟩ := hQf
  obtain ⟨c₁, hc₁⟩ := hRt
  obtain ⟨c₀, hc₀⟩ := hRf
  let t₁ : Fin 3 → D := ![a₁, b₁, c₁]
  let t₀ : Fin 3 → D := ![a₀, b₀, c₀]
  classical
  let z₁ : Fin 3 → D := fun k ↦ if k ∈ bp.left then t₀ k else t₁ k
  let z₂ : Fin 3 → D := fun k ↦ if k ∈ bp.left then t₁ k else t₀ k
  have hz₁ : ¬ (P (z₁ 0) ∧ Q (z₁ 1) ∧ R (z₁ 2)) := by
    obtain ⟨i₀, hi₀⟩ := bp.left_nonempty
    rcases eq_or_ne i₀ 0 with rfl | h0
    · rintro ⟨hP, _, _⟩
      simp only [z₁, hi₀, ↓reduceIte, t₀, Matrix.cons_val_zero] at hP
      exact ha₀ hP
    · rcases eq_or_ne i₀ 1 with rfl | h1
      · rintro ⟨_, hQ, _⟩
        simp only [z₁, hi₀, ↓reduceIte, t₀, Matrix.cons_val_one] at hQ
        exact hb₀ hQ
      · have hi2 : i₀ = 2 := by omega
        subst hi2
        rintro ⟨_, _, hR⟩
        simp only [z₁, hi₀, ↓reduceIte, t₀, Matrix.cons_val_two] at hR
        exact hc₀ hR
  have hz₂ : ¬ (P (z₂ 0) ∧ Q (z₂ 1) ∧ R (z₂ 2)) := by
    obtain ⟨j₀, hj₀⟩ := bp.right_nonempty
    have hj₀' : j₀ ∉ bp.left := Finset.disjoint_right.mp bp.disjoint hj₀
    rcases eq_or_ne j₀ 0 with rfl | h0
    · rintro ⟨hP, _, _⟩
      simp only [z₂, hj₀', ↓reduceIte, t₀, Matrix.cons_val_zero] at hP
      exact ha₀ hP
    · rcases eq_or_ne j₀ 1 with rfl | h1
      · rintro ⟨_, hQ, _⟩
        simp only [z₂, hj₀', ↓reduceIte, t₀, Matrix.cons_val_one] at hQ
        exact hb₀ hQ
      · have hj2 : j₀ = 2 := by omega
        subst hj2
        rintro ⟨_, _, hR⟩
        simp only [z₂, hj₀', ↓reduceIte, t₀, Matrix.cons_val_two] at hR
        exact hc₀ hR
  have hA : A (fun i : bp.left ↦ t₁ i.1) := by
    have h := ((hAB z₂).mp hz₂).1
    have heq : (fun i : bp.left ↦ z₂ i.1) = (fun i : bp.left ↦ t₁ i.1) := by
      ext i; simp [z₂, i.2]
    exact heq ▸ h
  have hB : B (fun j : bp.right ↦ t₁ j.1) := by
    have h := ((hAB z₁).mp hz₁).2
    have heq : (fun j : bp.right ↦ z₁ j.1) = (fun j : bp.right ↦ t₁ j.1) := by
      ext j
      have hj' : j.1 ∉ bp.left := Finset.disjoint_right.mp bp.disjoint j.2
      simp [z₁, hj']
    exact heq ▸ h
  have ht₁ : ¬ (P (t₁ 0) ∧ Q (t₁ 1) ∧ R (t₁ 2)) := (hAB t₁).mpr ⟨hA, hB⟩
  exact ht₁ ⟨ha₁, hb₁, hc₁⟩

/-- Negated teridentity `¬ I_3` is neither multiplicatively nor additively degenerate on any
domain `D` with at least two distinct elements (`Nontrivial D`). -/
theorem not_isDegenerate_neg_pluridentity {D : Type u} [Nontrivial D] :
    ¬ IsDegenerate (fun x : Fin 3 → D ↦ ¬ pluridentity D 3 x) ∧
    ¬ IsAdditivelyDegenerate (fun x : Fin 3 → D ↦ ¬ pluridentity D 3 x) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne D
  refine ⟨?_, ?_⟩
  · rintro ⟨bp, A, B, hAB⟩
    obtain ⟨i₀, hi₀⟩ := bp.left_nonempty
    obtain ⟨j₀, hj₀⟩ := bp.right_nonempty
    have hj₀' : j₀ ∉ bp.left := Finset.disjoint_right.mp bp.disjoint hj₀
    classical
    let z₁ : Fin 3 → D := fun k ↦ if k ∈ bp.left then a else b
    let z₂ : Fin 3 → D := fun k ↦ if k ∈ bp.left then b else a
    have hz₁ : ¬ pluridentity D 3 z₁ := by
      intro h
      have h01 := h i₀ j₀
      simp only [z₁, hi₀, hj₀', ↓reduceIte] at h01
      exact hab h01
    have hz₂ : ¬ pluridentity D 3 z₂ := by
      intro h
      have h01 := h i₀ j₀
      simp only [z₂, hi₀, hj₀', ↓reduceIte] at h01
      exact hab h01.symm
    have hA : A (fun _ : bp.left ↦ a) := by
      have h := ((hAB z₁).mp hz₁).1
      have heq : (fun i : bp.left ↦ z₁ i.1) = fun _ ↦ a := by ext i; simp [z₁, i.2]
      exact heq ▸ h
    have hB : B (fun _ : bp.right ↦ a) := by
      have h := ((hAB z₂).mp hz₂).2
      have heq : (fun j : bp.right ↦ z₂ j.1) = fun _ ↦ a := by
        ext j
        have hj' : j.1 ∉ bp.left := Finset.disjoint_right.mp bp.disjoint j.2
        simp [z₂, hj']
      exact heq ▸ h
    have ha : ¬ pluridentity D 3 (fun _ ↦ a) := (hAB (fun _ ↦ a)).mpr ⟨hA, hB⟩
    exact ha (fun _ _ ↦ rfl)
  · rintro ⟨bp, A, B, hAB⟩
    obtain ⟨i₀, hi₀⟩ := bp.left_nonempty
    obtain ⟨j₀, hj₀⟩ := bp.right_nonempty
    have hj₀' : j₀ ∉ bp.left := Finset.disjoint_right.mp bp.disjoint hj₀
    have ha : ¬ (¬ pluridentity D 3 (fun _ ↦ a)) := not_not.mpr (fun _ _ ↦ rfl)
    have hb : ¬ (¬ pluridentity D 3 (fun _ ↦ b)) := not_not.mpr (fun _ _ ↦ rfl)
    have hnotA : ¬ A (fun _ : bp.left ↦ a) := fun hA ↦ ha ((hAB (fun _ ↦ a)).mpr (Or.inl hA))
    have hnotB : ¬ B (fun _ : bp.right ↦ b) := fun hB ↦ hb ((hAB (fun _ ↦ b)).mpr (Or.inr hB))
    classical
    let z : Fin 3 → D := fun k ↦ if k ∈ bp.left then a else b
    have hz : ¬ pluridentity D 3 z := by
      intro h
      have h01 := h i₀ j₀
      simp only [z, hi₀, hj₀', ↓reduceIte] at h01
      exact hab h01
    have heqL : (fun i : bp.left ↦ z i.1) = fun _ ↦ a := by ext i; simp [z, i.2]
    have heqR : (fun j : bp.right ↦ z j.1) = fun _ ↦ b := by
      ext j
      have hj' : j.1 ∉ bp.left := Finset.disjoint_right.mp bp.disjoint j.2
      simp [z, hj']
    rcases (hAB z).mp hz with hA | hB
    · exact hnotA (heqL ▸ hA)
    · exact hnotB (heqR ▸ hB)

end Papers.arxiv_2406_14058
