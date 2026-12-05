module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Efrén Pérez Terrazas, Luis Fernando
   Tzec Poot, "A second note on homological systems", arXiv:2401.10069,
   https://arxiv.org/abs/2401.10069. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.PNat.Prime
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Extension.Linear

import Mathlib.Tactic.NormNum

/-!
# Preorders, Order Extensions, and Divisibility Linearizations

Formalization of Section 2 (pre-orders and divisibility examples) of *A second note on homological
systems* (`arXiv:2401.10069v1`), covering:

* Antisymmetrization quotients and Szpilrajn linear extensions;
* Pinned linear extensions for incomparable elements;
* Lexicographic linear extensions of divisibility on `ℕ+` graded by prime-factor multiplicity;
* The divisor-inversion construction, its sharp validity condition `¬ (m' ∣ d)`, and the explicit
  counterexample `(n, m) = (12, 9)` to the unguarded statement.

## Main declarations

* `Papers.«arxiv-2401.10069».preorderEquivRel`,
  `Papers.«arxiv-2401.10069».exists_linearOrder_extension`: antisymmetrization partial order and
  Szpilrajn linear extension.
* `Papers.«arxiv-2401.10069».toAntisymmetrization_le_of_le`,
  `Papers.«arxiv-2401.10069».exists_linearOrder_extension_with_pair`: monotonicity of the quotient
  map and existence of linear extensions orienting any incomparable pair in either direction.
* `Papers.«arxiv-2401.10069».primeFactorCount`,
  `Papers.«arxiv-2401.10069».lexDivOrder`,
  `Papers.«arxiv-2401.10069».isLinearOrder_lexDivOrder`,
  `Papers.«arxiv-2401.10069».lexDivOrder_of_dvd`: lexicographic linear extensions of divisibility
  on `ℕ+`.
* `Papers.«arxiv-2401.10069».inverterMap`,
  `Papers.«arxiv-2401.10069».inverterMap_injective`,
  `Papers.«arxiv-2401.10069».inverterOrder_lt_pair_of_not_dvd`,
  `Papers.«arxiv-2401.10069».inverterOrder_counterexample`: the divisor-inversion map, repaired
  order-reversal theorem under `¬ (m' ∣ d)`, and `(12, 9)` counterexample.

## Source correspondence

* `main.tex` (`arXiv:2401.10069v1`):
  - Lemma `\ref{growing}`: `preorderEquivRel`, `equivalence_preorderEquivRel`,
    `surjective_toAntisymmetrization`, `toAntisymmetrization_le_iff`,
    `exists_linearOrder_extension`.
  - Lemma `\ref{related}`: `toAntisymmetrization_le_of_le`,
    `exists_linearOrder_extension_with_pair`.
  - Example `\ref{naturals}`: `one_dvd_pnat`, `primeFactorCount`, `lexDivOrder`,
    `isLinearOrder_lexDivOrder`, `lexDivOrder_of_dvd`.
  - Example `\ref{inverter}`: `exists_lexDivOrder_with_pair_of_primeFactorCount_eq`,
    `isLinearOrder_comap_of_injective`, `inverterMap`, `inverterMap_injective`, `inverterOrder`,
    `isLinearOrder_inverterOrder`, `inverterOrder_of_dvd`, `inverterOrder_lt_pair_of_not_dvd`,
    `inverterOrder_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2401_10069

section Preorders

variable {C : Type*} [Preorder C]

/-- The equivalence relation `c₁ ~ c₂ ↔ c₁ ≤ c₂ ∧ c₂ ≤ c₁` induced by a preorder on `C`. -/
def preorderEquivRel (c₁ c₂ : C) : Prop :=
  c₁ ≤ c₂ ∧ c₂ ≤ c₁

@[simp]
lemma preorderEquivRel_iff (c₁ c₂ : C) :
    preorderEquivRel c₁ c₂ ↔ c₁ ≤ c₂ ∧ c₂ ≤ c₁ :=
  Iff.rfl

/-- `preorderEquivRel` coincides with Mathlib's `AntisymmRel (· ≤ ·)`. -/
lemma preorderEquivRel_eq_antisymmRel :
    preorderEquivRel (C := C) = AntisymmRel (· ≤ ·) :=
  rfl

/-- `preorderEquivRel` is an equivalence relation on `C`. -/
theorem equivalence_preorderEquivRel : Equivalence (preorderEquivRel (C := C)) :=
  ⟨fun _ ↦ ⟨le_rfl, le_rfl⟩, fun h ↦ ⟨h.2, h.1⟩, fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

/-- The canonical projection `toAntisymmetrization (· ≤ ·) : C → Antisymmetrization C (· ≤ ·)` is
surjective. -/
theorem surjective_toAntisymmetrization :
    Function.Surjective (toAntisymmetrization (α := C) (· ≤ ·)) :=
  Quot.mk_surjective

/-- Two equivalence classes in `Antisymmetrization C (· ≤ ·)` satisfy `π c₁ ≤ π c₂` if and only if
`c₁ ≤ c₂` in `C`. -/
theorem toAntisymmetrization_le_iff (c₁ c₂ : C) :
    toAntisymmetrization (· ≤ ·) c₁ ≤ toAntisymmetrization (· ≤ ·) c₂ ↔ c₁ ≤ c₂ :=
  toAntisymmetrization_le_toAntisymmetrization_iff

/-- The quotient `Antisymmetrization C (· ≤ ·)` carries a canonical partial order and admits a
linear extension `r` of that partial order. -/
theorem exists_linearOrder_extension :
    ∃ r : Antisymmetrization C (· ≤ ·) → Antisymmetrization C (· ≤ ·) → Prop,
      IsLinearOrder (Antisymmetrization C (· ≤ ·)) r ∧
        ∀ a b : Antisymmetrization C (· ≤ ·), a ≤ b → r a b :=
  extend_partialOrder (· ≤ ·)

/-- If `c₁ ≤ c₂` in the preorder `C`, then their images in `C / ~` satisfy both the induced
partial order and any linear extension `r` of it. -/
theorem toAntisymmetrization_le_of_le
    {r : Antisymmetrization C (· ≤ ·) → Antisymmetrization C (· ≤ ·) → Prop}
    (hr : ∀ a b : Antisymmetrization C (· ≤ ·), a ≤ b → r a b)
    {c₁ c₂ : C} (h : c₁ ≤ c₂) :
    toAntisymmetrization (· ≤ ·) c₁ ≤ toAntisymmetrization (· ≤ ·) c₂ ∧
      r (toAntisymmetrization (· ≤ ·) c₁) (toAntisymmetrization (· ≤ ·) c₂) :=
  ⟨toAntisymmetrization_le_toAntisymmetrization_iff.mpr h, hr _ _
    (toAntisymmetrization_le_toAntisymmetrization_iff.mpr h)⟩

private theorem isPartialOrder_with_pinned_pair {P : Type*} [PartialOrder P]
    {a b : P} (hba : ¬ b ≤ a) :
    IsPartialOrder P (fun x y ↦ x ≤ y ∨ x ≤ a ∧ b ≤ y) where
  refl x := Or.inl le_rfl
  trans := by
    rintro x y z (hxy | ⟨hxa, hby⟩) (hyz | ⟨hya, hbz⟩)
    · exact Or.inl (hxy.trans hyz)
    · exact Or.inr ⟨hxy.trans hya, hbz⟩
    · exact Or.inr ⟨hxa, hby.trans hyz⟩
    · exact (hba (hby.trans hya)).elim
  antisymm := by
    rintro x y (hxy | ⟨hxa, hby⟩) (hyx | ⟨hya, hbx⟩)
    · exact hxy.antisymm hyx
    · exact (hba (hbx.trans (hxy.trans hya))).elim
    · exact (hba (hby.trans (hyx.trans hxa))).elim
    · exact (hba (hby.trans hya)).elim

private theorem exists_linearOrder_with_pinned {P : Type*} [PartialOrder P]
    {a b : P} (hba : ¬ b ≤ a) :
    ∃ r : P → P → Prop, IsLinearOrder P r ∧ (∀ x y : P, x ≤ y → r x y) ∧ r a b := by
  have : IsPartialOrder P (fun x y ↦ x ≤ y ∨ x ≤ a ∧ b ≤ y) :=
    isPartialOrder_with_pinned_pair hba
  obtain ⟨r, hr, hle⟩ := extend_partialOrder (fun x y : P ↦ x ≤ y ∨ x ≤ a ∧ b ≤ y)
  exact ⟨r, hr, fun x y hxy ↦ hle _ _ (Or.inl hxy), hle _ _ (Or.inr ⟨le_rfl, le_rfl⟩)⟩

/-- If the classes of `c₁` and `c₂` are incomparable in `C / ~`, then there exist linear
extensions of the induced partial order making `π c₁ ⪯ π c₂` and `π c₂ ⪯ π c₁` respectively. -/
theorem exists_linearOrder_extension_with_pair {c₁ c₂ : C}
    (h₁₂ : ¬ toAntisymmetrization (· ≤ ·) c₁ ≤ toAntisymmetrization (· ≤ ·) c₂)
    (h₂₁ : ¬ toAntisymmetrization (· ≤ ·) c₂ ≤ toAntisymmetrization (· ≤ ·) c₁) :
    (∃ r₁ : Antisymmetrization C (· ≤ ·) → Antisymmetrization C (· ≤ ·) → Prop,
      IsLinearOrder (Antisymmetrization C (· ≤ ·)) r₁ ∧
        (∀ a b : Antisymmetrization C (· ≤ ·), a ≤ b → r₁ a b) ∧
        r₁ (toAntisymmetrization (· ≤ ·) c₁) (toAntisymmetrization (· ≤ ·) c₂)) ∧
    (∃ r₂ : Antisymmetrization C (· ≤ ·) → Antisymmetrization C (· ≤ ·) → Prop,
      IsLinearOrder (Antisymmetrization C (· ≤ ·)) r₂ ∧
        (∀ a b : Antisymmetrization C (· ≤ ·), a ≤ b → r₂ a b) ∧
        r₂ (toAntisymmetrization (· ≤ ·) c₂) (toAntisymmetrization (· ≤ ·) c₁)) :=
  ⟨exists_linearOrder_with_pinned h₂₁, exists_linearOrder_with_pinned h₁₂⟩

end Preorders

section DivisibilityExamples

/-- Under the divisibility partial order on `ℕ+`, `1` is the least element (`1 ∣ n` for all `n`). -/
theorem one_dvd_pnat (n : ℕ+) : (1 : ℕ+) ∣ n :=
  one_dvd n

/-- The total number of prime factors (counted with multiplicity) of a positive natural number. -/
def primeFactorCount (n : ℕ+) : ℕ :=
  (n : ℕ).primeFactorsList.length

@[simp]
lemma primeFactorCount_one : primeFactorCount 1 = 0 := by
  simp [primeFactorCount]

lemma primeFactorCount_mul (m n : ℕ+) :
    primeFactorCount (m * n) = primeFactorCount m + primeFactorCount n := by
  simp only [primeFactorCount, PNat.mul_coe]
  rw [Nat.perm_primeFactorsList_mul m.ne_zero n.ne_zero |>.length_eq, List.length_append]

lemma primeFactorCount_of_prime {p : ℕ+} (hp : (p : ℕ).Prime) :
    primeFactorCount p = 1 := by
  simp [primeFactorCount, Nat.primeFactorsList_prime hp]

lemma primeFactorCount_pos_of_ne_one {n : ℕ+} (hn : n ≠ 1) : 0 < primeFactorCount n := by
  have h1 : (n : ℕ) ≠ 1 := fun h ↦ hn (PNat.coe_inj.mp h)
  rcases List.eq_nil_or_concat (n : ℕ).primeFactorsList with hnil | ⟨l, a, hlist⟩
  · have := Nat.prod_primeFactorsList n.ne_zero
    rw [hnil, List.prod_nil] at this
    exact (h1 this.symm).elim
  · simp [primeFactorCount, hlist]

lemma primeFactorCount_le_of_dvd {m n : ℕ+} (h : m ∣ n) :
    primeFactorCount m ≤ primeFactorCount n := by
  obtain ⟨k, hk⟩ := h
  rw [hk, primeFactorCount_mul]
  exact Nat.le_add_right _ _

lemma eq_of_dvd_of_primeFactorCount_eq {m n : ℕ+} (h : m ∣ n)
    (hq : primeFactorCount m = primeFactorCount n) : m = n := by
  obtain ⟨k, hk⟩ := h
  rw [hk, primeFactorCount_mul] at hq
  have hk0 : primeFactorCount k = 0 := by omega
  have hk1 : k = 1 := by
    by_contra hne
    have := primeFactorCount_pos_of_ne_one hne
    omega
  rw [hk, hk1, mul_one]

/-- Lexicographic linear order on `ℕ+` induced by prime-factor multiplicity `primeFactorCount` and
arbitrary total orders `preceq q` on each level `{n : ℕ+ // primeFactorCount n = q}`. -/
def lexDivOrder
    (preceq : ∀ q : ℕ, {n : ℕ+ // primeFactorCount n = q} →
      {n : ℕ+ // primeFactorCount n = q} → Prop)
    (n m : ℕ+) : Prop :=
  if h : primeFactorCount n = primeFactorCount m then
    preceq (primeFactorCount n) ⟨n, rfl⟩ ⟨m, h.symm⟩
  else
    primeFactorCount n < primeFactorCount m

lemma lexDivOrder_of_lt
    (preceq : ∀ q : ℕ, {n : ℕ+ // primeFactorCount n = q} →
      {n : ℕ+ // primeFactorCount n = q} → Prop)
    {n m : ℕ+} (h : primeFactorCount n < primeFactorCount m) :
    lexDivOrder preceq n m := by
  simp [lexDivOrder, Nat.ne_of_lt h, h]

lemma lexDivOrder_lt_iff_of_lt
    (preceq : ∀ q : ℕ, {n : ℕ+ // primeFactorCount n = q} →
      {n : ℕ+ // primeFactorCount n = q} → Prop)
    {n m : ℕ+} (h : primeFactorCount n < primeFactorCount m) :
    lexDivOrder preceq n m ∧ ¬ lexDivOrder preceq m n := by
  refine ⟨lexDivOrder_of_lt preceq h, ?_⟩
  simp [lexDivOrder, Nat.ne_of_gt h, Nat.not_lt.mpr h.le]

private lemma preceq_congr
    (preceq : ∀ q : ℕ, {n : ℕ+ // primeFactorCount n = q} →
      {n : ℕ+ // primeFactorCount n = q} → Prop)
    {q₁ q₂ : ℕ} (hq : q₁ = q₂) {x y : ℕ+}
    (hx₁ : primeFactorCount x = q₁) (hy₁ : primeFactorCount y = q₁)
    (hx₂ : primeFactorCount x = q₂) (hy₂ : primeFactorCount y = q₂) :
    preceq q₁ ⟨x, hx₁⟩ ⟨y, hy₁⟩ ↔ preceq q₂ ⟨x, hx₂⟩ ⟨y, hy₂⟩ := by
  subst hq
  rfl

/-- `lexDivOrder preceq` is a linear order on `ℕ+` whenever each fiber relation `preceq q` is. -/
theorem isLinearOrder_lexDivOrder
    (preceq : ∀ q : ℕ, {n : ℕ+ // primeFactorCount n = q} →
      {n : ℕ+ // primeFactorCount n = q} → Prop)
    (hlin : ∀ q, IsLinearOrder {n : ℕ+ // primeFactorCount n = q} (preceq q)) :
    IsLinearOrder ℕ+ (lexDivOrder preceq) where
  refl n := by
    simp only [lexDivOrder, dite_true]
    exact (hlin (primeFactorCount n)).refl ⟨n, rfl⟩
  trans := by
    intro a b c hab hbc
    simp only [lexDivOrder] at hab hbc ⊢
    split_ifs at hab hbc ⊢ with hacq habq hbcq
    · have hbc' : preceq (primeFactorCount a) ⟨b, habq.symm⟩ ⟨c, hacq.symm⟩ :=
        (preceq_congr preceq habq habq.symm hacq.symm rfl hbcq.symm).mpr hbc
      exact (hlin (primeFactorCount a)).trans ⟨a, rfl⟩ ⟨b, habq.symm⟩ ⟨c, hacq.symm⟩ hab hbc'
    all_goals omega
  antisymm := by
    intro a b hab hba
    simp only [lexDivOrder] at hab hba
    split_ifs at hab hba with habq hbaq hbaq
    · have hba' : preceq (primeFactorCount a) ⟨b, habq.symm⟩ ⟨a, rfl⟩ :=
        (preceq_congr preceq habq habq.symm rfl rfl habq).mpr hba
      have heq := (hlin (primeFactorCount a)).antisymm ⟨a, rfl⟩ ⟨b, habq.symm⟩ hab hba'
      exact congrArg Subtype.val heq
    · omega
    · omega
    · omega
  total := by
    intro a b
    simp only [lexDivOrder]
    split_ifs with habq hbaq hbaq
    · rcases (hlin (primeFactorCount a)).total ⟨a, rfl⟩ ⟨b, habq.symm⟩ with h | h
      · exact Or.inl h
      · exact Or.inr ((preceq_congr preceq habq habq.symm rfl rfl habq).mp h)
    · omega
    · omega
    · omega

/-- Every lexicographic order `lexDivOrder preceq` extends the divisibility partial order on
`ℕ+`. -/
theorem lexDivOrder_of_dvd
    (preceq : ∀ q : ℕ, {n : ℕ+ // primeFactorCount n = q} →
      {n : ℕ+ // primeFactorCount n = q} → Prop)
    (hlin : ∀ q, IsLinearOrder {n : ℕ+ // primeFactorCount n = q} (preceq q))
    {m n : ℕ+} (h : m ∣ n) : lexDivOrder preceq m n := by
  have hle := primeFactorCount_le_of_dvd h
  rcases hle.lt_or_eq with hlt | heq
  · exact lexDivOrder_of_lt preceq hlt
  · obtain rfl := eq_of_dvd_of_primeFactorCount_eq h heq
    exact (isLinearOrder_lexDivOrder preceq hlin).refl m

/-- When two distinct positive naturals `n ≠ m` have equal prime-factor counts, there exist fiber
linear orders orienting `lexDivOrder` with `n ≺ m` and with `m ≺ n` respectively. -/
theorem exists_lexDivOrder_with_pair_of_primeFactorCount_eq {n m : ℕ+} (hne : n ≠ m)
    (hq : primeFactorCount n = primeFactorCount m) :
    (∃ preceq : ∀ q : ℕ, {k : ℕ+ // primeFactorCount k = q} →
        {k : ℕ+ // primeFactorCount k = q} → Prop,
      (∀ q, IsLinearOrder {k : ℕ+ // primeFactorCount k = q} (preceq q)) ∧
        lexDivOrder preceq n m ∧ ¬ lexDivOrder preceq m n) ∧
    (∃ preceq : ∀ q : ℕ, {k : ℕ+ // primeFactorCount k = q} →
        {k : ℕ+ // primeFactorCount k = q} → Prop,
      (∀ q, IsLinearOrder {k : ℕ+ // primeFactorCount k = q} (preceq q)) ∧
        lexDivOrder preceq m n ∧ ¬ lexDivOrder preceq n m) := by
  let fwd : ∀ q : ℕ, {k : ℕ+ // primeFactorCount k = q} →
      {k : ℕ+ // primeFactorCount k = q} → Prop := fun _ x y ↦ x.1 ≤ y.1
  let rev : ∀ q : ℕ, {k : ℕ+ // primeFactorCount k = q} →
      {k : ℕ+ // primeFactorCount k = q} → Prop := fun _ x y ↦ y.1 ≤ x.1
  have hfwd : ∀ q, IsLinearOrder {k : ℕ+ // primeFactorCount k = q} (fwd q) := fun _ ↦
    { refl := fun _ ↦ le_rfl
      trans := fun _ _ _ ↦ le_trans
      antisymm := fun _ _ h₁ h₂ ↦ Subtype.ext (le_antisymm h₁ h₂)
      total := fun x y ↦ le_total x.1 y.1 }
  have hrev : ∀ q, IsLinearOrder {k : ℕ+ // primeFactorCount k = q} (rev q) := fun _ ↦
    { refl := fun _ ↦ le_rfl
      trans := fun _ _ _ h₁ h₂ ↦ le_trans h₂ h₁
      antisymm := fun _ _ h₁ h₂ ↦ Subtype.ext (le_antisymm h₂ h₁)
      total := fun x y ↦ le_total y.1 x.1 }
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨⟨fwd, hfwd, by simp [lexDivOrder, hq, fwd, hlt.le],
        by simp [lexDivOrder, hq.symm, fwd, not_le.mpr hlt]⟩,
      ⟨rev, hrev, by simp [lexDivOrder, hq.symm, rev, hlt.le],
        by simp [lexDivOrder, hq, rev, not_le.mpr hlt]⟩⟩
  · exact ⟨⟨rev, hrev, by simp [lexDivOrder, hq, rev, hgt.le],
        by simp [lexDivOrder, hq.symm, rev, not_le.mpr hgt]⟩,
      ⟨fwd, hfwd, by simp [lexDivOrder, hq.symm, fwd, hgt.le],
        by simp [lexDivOrder, hq, fwd, not_le.mpr hgt]⟩⟩

/-- Any injective map `ι : A → B` into a type equipped with a linear order `r` induces a linear
order `fun a₁ a₂ ↦ r (ι a₁) (ι a₂)` on `A`. -/
theorem isLinearOrder_comap_of_injective {A B : Type*} {r : B → B → Prop} (hr : IsLinearOrder B r)
    {ι : A → B} (hι : Function.Injective ι) :
    IsLinearOrder A (fun a₁ a₂ ↦ r (ι a₁) (ι a₂)) where
  refl _ := hr.refl _
  trans _ _ _ := hr.trans _ _ _
  antisymm _ _ hab hba := hι (hr.antisymm _ _ hab hba)
  total _ _ := hr.total _ _

/-- The divisor-inversion map `i(a) = n' * a` if `m' ∣ a`, else `i(a) = a`. -/
def inverterMap (n' m' a : ℕ+) : ℕ+ :=
  if (m' : ℕ) ∣ (a : ℕ) then n' * a else a

/-- The map `inverterMap n' m'` is always injective on `ℕ+`. -/
theorem inverterMap_injective (n' m' : ℕ+) : Function.Injective (inverterMap n' m') := by
  intro a b hab
  simp only [inverterMap] at hab
  split_ifs at hab with ha hb hb
  · exact mul_left_cancel hab
  · exfalso
    apply hb
    rw [← hab]
    exact dvd_mul_of_dvd_right ha (n' : ℕ)
  · exfalso
    apply ha
    rw [hab]
    exact dvd_mul_of_dvd_right hb (n' : ℕ)
  · exact hab

/-- `inverterMap n' m'` preserves divisibility on `ℕ+`. -/
theorem inverterMap_dvd_of_dvd (n' m' : ℕ+) {a b : ℕ+} (h : a ∣ b) :
    inverterMap n' m' a ∣ inverterMap n' m' b := by
  have hnat : (a : ℕ) ∣ (b : ℕ) := PNat.dvd_iff.mp h
  simp only [inverterMap]
  split_ifs with ha hb hb
  · exact mul_dvd_mul_left n' h
  · exact (hb (ha.trans hnat)).elim
  · exact h.trans (dvd_mul_left b n')
  · exact h

/-- The linear order on `ℕ+` pulled back along `inverterMap n' m'` from `lexDivOrder preceq`. -/
def inverterOrder (n' m' : ℕ+)
    (preceq : ∀ q : ℕ, {n : ℕ+ // primeFactorCount n = q} →
      {n : ℕ+ // primeFactorCount n = q} → Prop)
    (a b : ℕ+) : Prop :=
  lexDivOrder preceq (inverterMap n' m' a) (inverterMap n' m' b)

/-- `inverterOrder n' m' preceq` is a linear order on `ℕ+` extending divisibility. -/
theorem isLinearOrder_inverterOrder (n' m' : ℕ+)
    (preceq : ∀ q : ℕ, {n : ℕ+ // primeFactorCount n = q} →
      {n : ℕ+ // primeFactorCount n = q} → Prop)
    (hlin : ∀ q, IsLinearOrder {n : ℕ+ // primeFactorCount n = q} (preceq q)) :
    IsLinearOrder ℕ+ (inverterOrder n' m' preceq) :=
  isLinearOrder_comap_of_injective (isLinearOrder_lexDivOrder preceq hlin)
    (inverterMap_injective n' m')

/-- `inverterOrder n' m' preceq` extends the divisibility partial order on `ℕ+`. -/
theorem inverterOrder_of_dvd (n' m' : ℕ+)
    (preceq : ∀ q : ℕ, {n : ℕ+ // primeFactorCount n = q} →
      {n : ℕ+ // primeFactorCount n = q} → Prop)
    (hlin : ∀ q, IsLinearOrder {n : ℕ+ // primeFactorCount n = q} (preceq q))
    {a b : ℕ+} (hab : a ∣ b) : inverterOrder n' m' preceq a b :=
  lexDivOrder_of_dvd preceq hlin (inverterMap_dvd_of_dvd n' m' hab)

/-- When `d = gcd n m`, `n = n' * d`, and `m = m' * d` are divisibility-incomparable (so
`Coprime n' m'`) and `¬ (m' ∣ d)` (equivalently `¬ (m' ∣ n)`), `inverterOrder n' m'` satisfies both
`n' ≺ m'` and `n ≺ m`. -/
theorem inverterOrder_lt_pair_of_not_dvd {n m d n' m' : ℕ+}
    (hn : n = n' * d) (hm : m = m' * d) (hcop : Nat.Coprime (n' : ℕ) (m' : ℕ))
    (hmn : ¬ m ∣ n) (hmd : ¬ m' ∣ d)
    (preceq : ∀ q : ℕ, {k : ℕ+ // primeFactorCount k = q} →
      {k : ℕ+ // primeFactorCount k = q} → Prop) :
    (inverterOrder n' m' preceq n' m' ∧ ¬ inverterOrder n' m' preceq m' n') ∧
    (inverterOrder n' m' preceq n m ∧ ¬ inverterOrder n' m' preceq m n) := by
  have hm'_ne_one : m' ≠ 1 := by
    rintro rfl
    exact hmd (one_dvd d)
  have hm'_pos : 0 < primeFactorCount m' := primeFactorCount_pos_of_ne_one hm'_ne_one
  have hm'n' : ¬ (m' : ℕ) ∣ (n' : ℕ) :=
    fun h ↦ hmn (hm ▸ hn ▸ mul_dvd_mul_right (PNat.dvd_iff.mpr h) d)
  have hm'n : ¬ (m' : ℕ) ∣ (n : ℕ) := by
    intro h
    have hdvd : (m' : ℕ) ∣ (n' : ℕ) * (d : ℕ) := by
      simpa [hn, PNat.mul_coe] using h
    exact hmd (PNat.dvd_iff.mpr (hcop.symm.dvd_of_dvd_mul_left hdvd))
  have hm'm : (m' : ℕ) ∣ (m : ℕ) := PNat.dvd_iff.mp (hm ▸ dvd_mul_right m' d)
  have hi_n' : inverterMap n' m' n' = n' := by simp [inverterMap, hm'n']
  have hi_m' : inverterMap n' m' m' = n' * m' := by simp [inverterMap]
  have hi_n : inverterMap n' m' n = n := by simp [inverterMap, hm'n]
  have hi_m : inverterMap n' m' m = n' * m := by simp [inverterMap, hm'm]
  have hq1 : primeFactorCount (inverterMap n' m' n') <
      primeFactorCount (inverterMap n' m' m') := by
    rw [hi_n', hi_m', primeFactorCount_mul]
    omega
  have hq2 : primeFactorCount (inverterMap n' m' n) <
      primeFactorCount (inverterMap n' m' m) := by
    rw [hi_n, hi_m, hm, hn, primeFactorCount_mul, primeFactorCount_mul, primeFactorCount_mul]
    omega
  exact ⟨lexDivOrder_lt_iff_of_lt preceq hq1, lexDivOrder_lt_iff_of_lt preceq hq2⟩

/-- Counterexample showing that `¬ (m' ∣ d)` is essential for `n ≺ m` in `inverterOrder`: for
`n = 12` and `m = 9`, we have `¬ (12 ∣ 9)`, `¬ (9 ∣ 12)`,
`primeFactorCount 9 = 2 < 3 = primeFactorCount 12`, `d = 3`, `n' = 4`, `m' = 3` (`Coprime 4 3`),
yet `m' ∣ d` (`3 ∣ 3`), so `i(12) = 48` has `5` prime factors while `i(9) = 36` has `4` prime
factors; hence `9 ≺ 12` in every `inverterOrder 4 3`. -/
theorem inverterOrder_counterexample
    (preceq : ∀ q : ℕ, {k : ℕ+ // primeFactorCount k = q} →
      {k : ℕ+ // primeFactorCount k = q} → Prop) :
    let n : ℕ+ := 12
    let m : ℕ+ := 9
    let d : ℕ+ := 3
    let n' : ℕ+ := 4
    let m' : ℕ+ := 3
    ¬ n ∣ m ∧ ¬ m ∣ n ∧ primeFactorCount m < primeFactorCount n ∧
      n = n' * d ∧ m = m' * d ∧ Nat.Coprime (n' : ℕ) (m' : ℕ) ∧
      inverterOrder n' m' preceq m n ∧ ¬ inverterOrder n' m' preceq n m := by
  intro n m d n' m'
  have hq2 : primeFactorCount 2 = 1 := primeFactorCount_of_prime Nat.prime_two
  have hq3 : primeFactorCount 3 = 1 := primeFactorCount_of_prime Nat.prime_three
  have h12_not_9 : ¬ n ∣ m := by rw [PNat.dvd_iff]; decide
  have h9_not_12 : ¬ m ∣ n := by rw [PNat.dvd_iff]; decide
  have hq_9 : primeFactorCount m = 2 := by
    have hm_eq : m = (3 : ℕ+) * 3 := rfl
    rw [hm_eq, primeFactorCount_mul, hq3]
  have hq_12 : primeFactorCount n = 3 := by
    have hn_eq : n = (2 : ℕ+) * 2 * 3 := rfl
    rw [hn_eq, primeFactorCount_mul, primeFactorCount_mul, hq2, hq3]
  have hn_eq : n = n' * d := rfl
  have hm_eq : m = m' * d := rfl
  have hcop : Nat.Coprime (n' : ℕ) (m' : ℕ) := by decide
  have hi_m : inverterMap n' m' m = 36 := by decide
  have hi_n : inverterMap n' m' n = 48 := by decide
  have hq_36 : primeFactorCount 36 = 4 := by
    have h36 : (36 : ℕ+) = 2 * 2 * 3 * 3 := rfl
    rw [h36, primeFactorCount_mul, primeFactorCount_mul, primeFactorCount_mul, hq2, hq3]
  have hq_48 : primeFactorCount 48 = 5 := by
    have h48 : (48 : ℕ+) = 2 * 2 * 2 * 2 * 3 := rfl
    rw [h48, primeFactorCount_mul, primeFactorCount_mul, primeFactorCount_mul,
      primeFactorCount_mul, hq2, hq3]
  have hlt : primeFactorCount (inverterMap n' m' m) <
      primeFactorCount (inverterMap n' m' n) := by
    rw [hi_m, hi_n, hq_36, hq_48]
    omega
  refine ⟨h12_not_9, h9_not_12, ?_, hn_eq, hm_eq, hcop, lexDivOrder_lt_iff_of_lt preceq hlt⟩
  omega

end DivisibilityExamples

end Papers.arxiv_2401_10069
