module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Nola, Giacomo Lenzi, Brunella
   Gerla, "Tropicalization through the lens of {\L}ukasiewicz logic, with a topos theoretic
   perspective", arXiv:2409.08682 (v1), https://arxiv.org/abs/2409.08682. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Geometric.GeometricTheory
public import PaperLib.ModelTheory.Algebra.RegularlyOrderedGroup
public import PaperLib.Algebra.MVAlgebra.DeltaEquivalence
public import PaperLib.Algebra.MVAlgebra.Hyperarchimedean

/-!
# Geometric Axiomatizability of Ordered Subgroups of $\mathbb{Q}$ and $Perf^{\mathbb{Q}}$

Formalizes Section 4 (`main.tex`, lines 490--531) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `mvLanguage`, `mvStructure`, `mvTerm`, and equivalences with `MVHom` / `MVEquiv`.
- **Theorem 4.2** (`isGeometricAxiomatizable_ratSubgroups`): ordered subgroups of `ℚ` are
  geometrically axiomatizable in `orderedGroupLanguage`.
- **Theorem 4.3** (`isGeometricAxiomatizable_perfQ`, `not_isGeometricAxiomatizable_perfQPos`):
  `Perf^ℚ` (including `Bool ≃_MV Delta ⊥`) is geometrically axiomatizable in `mvLanguage`,
  whereas `Perf^ℚ_{>0}` (`Nontrivial H`) fails directed-colimit closure via `ChangChain → Bool`.
-/

@[expose] public section

universe u v u' uι w

namespace Papers.arxiv_2409_08682

open FirstOrder FirstOrder.Language

/-! ### Section 1: First-Order Language of MV-Algebras and Bridges -/

section MVLanguage

/-- Function symbols for the first-order language of MV-algebras `{0, ¬, ⊕}`. -/
inductive MVFunc : ℕ → Type
  | zero : MVFunc 0 | neg : MVFunc 1 | add : MVFunc 2
  deriving DecidableEq

/-- First-order language of MV-algebras with signature `{0, ¬, ⊕}`. -/
def mvLanguage : Language.{0, 0} where
  Functions := MVFunc; Relations := fun _ ↦ Empty

/-- Zero constant symbol in `mvLanguage`. -/
abbrev mvZeroFunc : mvLanguage.Functions 0 := MVFunc.zero
/-- Unary negation symbol in `mvLanguage`. -/
abbrev mvNegFunc : mvLanguage.Functions 1 := MVFunc.neg
/-- Binary Łukasiewicz addition symbol in `mvLanguage`. -/
abbrev mvAddFunc : mvLanguage.Functions 2 := MVFunc.add

/-- Explicit `mvLanguage.Structure A` from raw operations `(add, neg, zero)`. -/
@[instance_reducible]
def mvStructureRaw (A : Type*) (add : A → A → A) (neg : A → A) (zero : A) :
    mvLanguage.Structure A where
  funMap {_}
    | .zero => fun _ ↦ zero
    | .neg => fun xs ↦ neg (xs 0)
    | .add => fun xs ↦ add (xs 0) (xs 1)
  RelMap {_} r := r.elim

/-- Canonical `mvLanguage.Structure A` induced by an `[MVAlgebra A]` instance. -/
@[instance_reducible]
def mvStructure (A : Type*) [MVAlgebra A] : mvLanguage.Structure A :=
  mvStructureRaw A MVAlgebra.mvAdd MVAlgebra.mvNeg MVAlgebra.mvZero

section MVStructureSimp
variable {A : Type*} [MVAlgebra A]
attribute [local instance] mvStructure
@[simp] theorem funMap_mvZero (xs : Fin 0 → A) :
    Structure.funMap (L := mvLanguage) mvZeroFunc xs = MVAlgebra.mvZero := rfl
@[simp] theorem funMap_mvNeg (xs : Fin 1 → A) :
    Structure.funMap (L := mvLanguage) mvNegFunc xs = MVAlgebra.mvNeg (xs 0) := rfl
@[simp] theorem funMap_mvAdd (xs : Fin 2 → A) :
    Structure.funMap (L := mvLanguage) mvAddFunc xs = MVAlgebra.mvAdd (xs 0) (xs 1) := rfl
end MVStructureSimp

namespace mvTerm
variable {α : Type*}
/-- Constant `0` term in `mvLanguage`. -/
def zero : mvLanguage.Term α := Constants.term mvZeroFunc
/-- Unary negation term in `mvLanguage`. -/
def neg (t : mvLanguage.Term α) : mvLanguage.Term α := Functions.apply₁ mvNegFunc t
/-- Binary Łukasiewicz sum term in `mvLanguage`. -/
def add (t₁ t₂ : mvLanguage.Term α) : mvLanguage.Term α := Functions.apply₂ mvAddFunc t₁ t₂
/-- Constant `1 = ¬0` term in `mvLanguage`. -/
def one : mvLanguage.Term α := neg zero
/-- Derived Łukasiewicz product term `t₁ ⊙ t₂ = ¬(¬t₁ ⊕ ¬t₂)`. -/
def mul (t₁ t₂ : mvLanguage.Term α) : mvLanguage.Term α := neg (add (neg t₁) (neg t₂))
/-- Derived truncated subtraction term `t₁ ⊖ t₂ = t₁ ⊙ ¬t₂`. -/
def sub (t₁ t₂ : mvLanguage.Term α) : mvLanguage.Term α := mul t₁ (neg t₂)
/-- Iterated Łukasiewicz sum term `n · t`. -/
def nsmul : ℕ → mvLanguage.Term α → mvLanguage.Term α
  | 0, _ => zero | n + 1, t => add (nsmul n t) t

section Realize
variable {A : Type*} [MVAlgebra A]
attribute [local instance] mvStructure
@[simp] theorem realize_zero (v : α → A) :
    Term.realize v (zero : mvLanguage.Term α) = MVAlgebra.mvZero := rfl
@[simp] theorem realize_neg (v : α → A) (t : mvLanguage.Term α) :
    Term.realize v (neg t) = MVAlgebra.mvNeg (Term.realize v t) := rfl
@[simp] theorem realize_add (v : α → A) (t₁ t₂ : mvLanguage.Term α) :
    Term.realize v (add t₁ t₂) = MVAlgebra.mvAdd (Term.realize v t₁) (Term.realize v t₂) := rfl
@[simp] theorem realize_one (v : α → A) :
    Term.realize v (one : mvLanguage.Term α) = MVAlgebra.mvOne := rfl
@[simp] theorem realize_mul (v : α → A) (t₁ t₂ : mvLanguage.Term α) :
    Term.realize v (mul t₁ t₂) = MVAlgebra.mvMul (Term.realize v t₁) (Term.realize v t₂) := rfl
@[simp] theorem realize_sub (v : α → A) (t₁ t₂ : mvLanguage.Term α) :
    Term.realize v (sub t₁ t₂) = MVAlgebra.mvSub (Term.realize v t₁) (Term.realize v t₂) := rfl
@[simp] theorem realize_nsmul (v : α → A) (n : ℕ) (t : mvLanguage.Term α) :
    Term.realize v (nsmul n t) = MVAlgebra.mvNSMul n (Term.realize v t) := by
  induction n with | zero => rfl | succ n ih => simp [nsmul, ih, MVAlgebra.mvNSMul_succ]
end Realize
end mvTerm

section Bridges
variable {A B : Type*} [MVAlgebra A] [MVAlgebra B]
attribute [local instance] mvStructure

/-- Converts an `MVHom A B` to a first-order `mvLanguage`-homomorphism. -/
def structureHomOfMVHom (f : MVHom A B) : A →[mvLanguage] B where
  toFun := f
  map_fun' {n} fn xs := by
    cases fn with
    | zero => exact f.map_mvZero | neg => exact f.map_mvNeg _ | add => exact f.map_mvAdd _ _
  map_rel' r := r.elim

@[simp] theorem structureHomOfMVHom_apply (f : MVHom A B) (x : A) :
    structureHomOfMVHom f x = f x := rfl

/-- Extracts an `MVHom A B` from an `mvLanguage`-homomorphism. -/
def mvHomOfStructureHom (f : A →[mvLanguage] B) : MVHom A B where
  toFun := f
  map_mvZero' := by simpa using f.map_fun mvZeroFunc ![]
  map_mvNeg' x := by simpa using f.map_fun mvNegFunc ![x]
  map_mvAdd' x y := by simpa using f.map_fun mvAddFunc ![x, y]

@[simp] theorem mvHomOfStructureHom_apply (f : A →[mvLanguage] B) (x : A) :
    mvHomOfStructureHom f x = f x := rfl

/-- Converts an `MVEquiv A B` into an `mvLanguage`-equivalence. -/
def structureEquivOfMVEquiv (e : MVEquiv A B) : A ≃[mvLanguage] B where
  toEquiv := e.toEquiv
  map_fun' {n} fn xs := by
    cases fn with
    | zero => exact e.map_mvZero | neg => exact e.map_mvNeg _ | add => exact e.map_mvAdd _ _
  map_rel' r := r.elim

/-- Extracts an `MVEquiv A B` from an `mvLanguage`-equivalence. -/
def mvEquivOfStructureEquiv (e : A ≃[mvLanguage] B) : MVEquiv A B where
  toFun := e; invFun := e.symm; left_inv := e.symm_apply_apply; right_inv := e.apply_symm_apply
  map_mvZero' := by simpa using e.map_fun mvZeroFunc ![]
  map_mvNeg' x := by simpa using e.map_fun mvNegFunc ![x]
  map_mvAdd' x y := by simpa using e.map_fun mvAddFunc ![x, y]

/-- `mvLanguage`-isomorphism coincides with `MVEquiv`. -/
theorem mvStructure_equiv_iff : Nonempty (A ≃[mvLanguage] B) ↔ Nonempty (MVEquiv A B) :=
  ⟨fun ⟨e⟩ ↦ ⟨mvEquivOfStructureEquiv e⟩, fun ⟨e⟩ ↦ ⟨structureEquivOfMVEquiv e⟩⟩

end Bridges

private theorem mvStructureRaw_ofStructure (A : Type*) [S : mvLanguage.Structure A] :
    mvStructureRaw A (fun x y ↦ S.funMap mvAddFunc ![x, y])
      (fun x ↦ S.funMap mvNegFunc ![x]) (S.funMap mvZeroFunc ![]) = S := by
  apply Language.Structure.ext <;> funext n s xs
  · cases s with
    | zero => exact congrArg (S.funMap mvZeroFunc) (Subsingleton.elim ![] xs)
    | neg => exact congrArg (S.funMap mvNegFunc) (funext fun i ↦ by fin_cases i; rfl)
    | add => exact congrArg (S.funMap mvAddFunc) (funext fun i ↦ by fin_cases i <;> rfl)
  · exact s.elim

end MVLanguage

/-! ### Section 2: Geometric Combinators and Rank-1 Rational Subgroup Criterion -/

section CombinatorsAndRankOne

/-- Binary disjunction over branching carrier `ℕ`. -/
noncomputable def gOr {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    (φ ψ : L.GeometricFormula ℕ α n) : L.GeometricFormula ℕ α n :=
  .iSup fun k : ℕ ↦ if k = 0 then φ else ψ

@[simp] theorem realize_gOr {L : Language.{u, v}} {α : Type u'} {n : ℕ}
    {M : Type w} [L.Structure M] (φ ψ : L.GeometricFormula ℕ α n)
    (v : α → M) (xs : Fin n → M) :
    (gOr φ ψ).Realize v xs ↔ φ.Realize v xs ∨ ψ.Realize v xs := by
  rw [gOr, GeometricFormula.realize_iSup]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h.elim (fun h1 ↦ ⟨0, h1⟩) (fun h2 ↦ ⟨1, h2⟩)⟩
  split_ifs at hk <;> [exact Or.inl hk; exact Or.inr hk]

/-- Injective pairing `ℕ × ℕ → ℕ` via `2^a * (2b + 1)`. -/
def pairNat (a b : ℕ) : ℕ := 2 ^ a * (2 * b + 1)

theorem pairNat_inj {a₁ b₁ a₂ b₂ : ℕ} (h : pairNat a₁ b₁ = pairNat a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  wlog hle : a₁ ≤ a₂ generalizing a₁ b₁ a₂ b₂
  · exact let ⟨h1, h2⟩ := this h.symm (Nat.le_of_not_ge hle); ⟨h1.symm, h2.symm⟩
  dsimp only [pairNat] at h
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact ⟨rfl, by have := Nat.mul_left_cancel (Nat.two_pow_pos a₁) h; omega⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt; exfalso
    have hpow : 2 ^ (a₁ + k + 1) = 2 ^ a₁ * (2 * 2 ^ k) := by
      rw [Nat.add_assoc, pow_add, pow_succ]; ring
    rw [hpow, mul_assoc] at h
    have h2 := Nat.mul_left_cancel (Nat.two_pow_pos a₁) h
    have : 2 * 2 ^ k * (2 * b₂ + 1) = 2 * (2 ^ k * (2 * b₂ + 1)) := by ring
    omega

/-- Injective encoding `ℤ → ℕ`. -/
def encodeInt : ℤ → ℕ | .ofNat n => 2 * n | .negSucc n => 2 * n + 1

theorem encodeInt_inj : Function.Injective encodeInt := by
  intro a b h
  cases a <;> cases b <;> dsimp [encodeInt] at h <;> first | exfalso; omega | congr 1; omega

private def encodeNatInt (p : ℕ × ℤ) : ℕ := pairNat p.1 (encodeInt p.2)
private def encodeNatNat (p : ℕ × ℕ) : ℕ := pairNat p.1 p.2
private lemma encodeNatInt_inj : Function.Injective encodeNatInt :=
  fun _ _ h ↦ let ⟨h1, h2⟩ := pairNat_inj h; Prod.ext h1 (encodeInt_inj h2)
private lemma encodeNatNat_inj : Function.Injective encodeNatNat :=
  fun _ _ h ↦ let ⟨h1, h2⟩ := pairNat_inj h; Prod.ext h1 h2

private lemma rat_cross_le {n q : ℕ} {m p : ℤ} {x a b : ℚ} (hx : 0 < x)
    (hn : 0 < n) (hq : 0 < q) (ha : (n : ℚ) * a = m * x) (hb : (q : ℚ) * b = p * x)
    (hle : (n : ℤ) * p ≤ m * (q : ℤ)) : b ≤ a := by
  have hmul : (n : ℚ) * (q : ℚ) * b ≤ (n : ℚ) * (q : ℚ) * a := by
    have h1 : (n : ℚ) * (q : ℚ) * b = ((n : ℤ) * p : ℚ) * x := by
      calc (n : ℚ) * (q : ℚ) * b = (n : ℚ) * ((q : ℚ) * b) := by ring
        _ = ((n : ℤ) * p : ℚ) * x := by rw [hb]; push_cast; ring
    have h2 : (n : ℚ) * (q : ℚ) * a = (m * (q : ℤ) : ℚ) * x := by
      calc (n : ℚ) * (q : ℚ) * a = (q : ℚ) * ((n : ℚ) * a) := by ring
        _ = (m * (q : ℤ) : ℚ) * x := by rw [ha]; push_cast; ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hx.le
  exact le_of_mul_le_mul_left hmul (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hq))

private lemma rat_cross_lt {n q : ℕ} {m p : ℤ} {x a b : ℚ} (hx : 0 < x)
    (hn : 0 < n) (hq : 0 < q) (ha : (n : ℚ) * a = m * x) (hb : (q : ℚ) * b = p * x)
    (hlt : m * (q : ℤ) < (n : ℤ) * p) : a < b := by
  have hmul : (n : ℚ) * (q : ℚ) * a < (n : ℚ) * (q : ℚ) * b := by
    have h1 : (n : ℚ) * (q : ℚ) * a = (m * (q : ℤ) : ℚ) * x := by
      calc (n : ℚ) * (q : ℚ) * a = (q : ℚ) * ((n : ℚ) * a) := by ring
        _ = (m * (q : ℤ) : ℚ) * x := by rw [ha]; push_cast; ring
    have h2 : (n : ℚ) * (q : ℚ) * b = ((n : ℤ) * p : ℚ) * x := by
      calc (n : ℚ) * (q : ℚ) * b = (n : ℚ) * ((q : ℚ) * b) := by ring
        _ = ((n : ℤ) * p : ℚ) * x := by rw [hb]; push_cast; ring
    rw [h1, h2]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hx
  exact lt_of_mul_lt_mul_left hmul (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hq)).le

section OrderedGroupRankOne

private lemma nsmul_pos_of_pos {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] {x : G} (hx : 0 < x) : ∀ {n : ℕ}, 0 < n → 0 < n • x
  | 0, hn => absurd hn (Nat.lt_irrefl 0)
  | 1, _ => by simpa using hx
  | n + 2, _ => by rw [succ_nsmul]; exact add_pos (nsmul_pos_of_pos hx (Nat.succ_pos n)) hx

private lemma nsmul_le_nsmul_iff_of_total {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] (htotal : ∀ x y : G, x ≤ y ∨ y ≤ x) {n : ℕ} (hn : 0 < n) (a b : G) :
    n • a ≤ n • b ↔ a ≤ b := by
  refine ⟨fun h ↦ (htotal a b).elim id fun hba ↦ ?_, fun h ↦ nsmul_le_nsmul_right h n⟩
  by_cases heq : a = b
  · subst heq; exact le_rfl
  · exfalso
    have hn_pos : 0 < n • (a - b) := nsmul_pos_of_pos (sub_pos.mpr (lt_of_le_of_ne' hba heq)) hn
    rw [nsmul_sub, sub_pos] at hn_pos; exact not_lt_of_ge h hn_pos

private lemma zsmul_nonneg_iff_of_pos {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] {x : G} (hx : 0 < x) (z : ℤ) : 0 ≤ z • x ↔ 0 ≤ z := by
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul, Int.natCast_nonneg, iff_true]
    exact nsmul_nonneg hx.le n
  | negSucc n =>
    simp only [negSucc_zsmul, Left.nonneg_neg_iff]
    exact ⟨fun h ↦ absurd h (not_le_of_gt (nsmul_pos_of_pos hx (Nat.succ_pos n))),
      fun h ↦ by omega⟩

private lemma zsmul_le_zsmul_iff_of_pos {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] {x : G} (hx : 0 < x) (z₁ z₂ : ℤ) : z₁ • x ≤ z₂ • x ↔ z₁ ≤ z₂ := by
  rw [← sub_nonneg (a := z₂ • x) (b := z₁ • x), sub_eq_add_neg, ← sub_zsmul x z₂ z₁,
    zsmul_nonneg_iff_of_pos hx, sub_nonneg]

private lemma zsmul_eq_zsmul_iff_of_pos {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] {x : G} (hx : 0 < x) (z₁ z₂ : ℤ) : z₁ • x = z₂ • x ↔ z₁ = z₂ :=
  ⟨fun h ↦ le_antisymm ((zsmul_le_zsmul_iff_of_pos hx z₁ z₂).1 h.le)
    ((zsmul_le_zsmul_iff_of_pos hx z₂ z₁).1 h.ge), fun h ↦ h ▸ rfl⟩

/-- Any totally ordered abelian group satisfying rank-`≤ 1` commensurability is order-isomorphic
to an additive subgroup `H : AddSubgroup ℚ`. -/
theorem exists_addSubgroupRat_orderIso {G : Type u} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] (htotal : ∀ x y : G, x ≤ y ∨ y ≤ x)
    (hcomm : ∀ x y : G, x ≠ 0 → ∃ (m : ℕ) (n : ℤ), 0 < m ∧ m • y = n • x) :
    ∃ H : AddSubgroup ℚ, Nonempty (G ≃+o H) := by
  classical
  by_cases hnt : ∃ x : G, x ≠ 0
  · obtain ⟨x, hx⟩ := hnt
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : G, 0 < x₀ := (htotal 0 x).elim
      (fun h0 ↦ ⟨x, lt_of_le_of_ne h0 hx.symm⟩)
      (fun hx0 ↦ ⟨-x, neg_pos.mpr (lt_of_le_of_ne hx0 hx)⟩)
    let w (y : G) := hcomm x₀ y hx₀.ne'
    let m (y : G) : ℕ := (w y).choose; let n (y : G) : ℤ := (w y).choose_spec.choose
    have hm_pos (y : G) : 0 < m y := (w y).choose_spec.choose_spec.1
    have hmn (y : G) : m y • y = n y • x₀ := (w y).choose_spec.choose_spec.2
    have hscale (y : G) (k : ℕ) : (k * m y) • y = ((k : ℤ) * n y) • x₀ := by
      rw [mul_nsmul', hmn y, ← natCast_zsmul, ← mul_zsmul]
    let φ (y : G) : ℚ := (n y : ℚ) / (m y : ℚ)
    have hratio : ∀ (y : G) (m' : ℕ) (n' : ℤ), 0 < m' → m' • y = n' • x₀ →
        (n' : ℚ) / (m' : ℚ) = φ y := by
      intro y m' n' hm' heq
      have hG : ((m' : ℤ) * n y) • x₀ = ((m y : ℤ) * n') • x₀ := by
        calc ((m' : ℤ) * n y) • x₀ = (m' * m y) • y := (hscale y m').symm
          _ = m y • (m' • y) := by rw [Nat.mul_comm, mul_nsmul']
          _ = ((m y : ℤ) * n') • x₀ := by rw [heq, ← natCast_zsmul, ← mul_zsmul]
      have hZ := (zsmul_eq_zsmul_iff_of_pos hx₀ _ _).1 hG
      rw [div_eq_div_iff (Nat.cast_ne_zero.mpr hm'.ne') (Nat.cast_ne_zero.mpr (hm_pos y).ne'),
        mul_comm (n' : ℚ), mul_comm (n y : ℚ)]
      exact_mod_cast hZ.symm
    have hφ_zero : φ 0 = 0 := by rw [← hratio 0 1 0 Nat.one_pos (by simp)]; simp
    have hφ_add : ∀ y₁ y₂ : G, φ (y₁ + y₂) = φ y₁ + φ y₂ := by
      intro y₁ y₂
      have heq : (m y₁ * m y₂) • (y₁ + y₂) = ((m y₂ : ℤ) * n y₁ + (m y₁ : ℤ) * n y₂) • x₀ := by
        rw [smul_add, add_zsmul, Nat.mul_comm (m y₁) (m y₂), hscale y₁ (m y₂),
          Nat.mul_comm (m y₂) (m y₁), hscale y₂ (m y₁)]
      rw [← hratio (y₁ + y₂) (m y₁ * m y₂) _ (Nat.mul_pos (hm_pos y₁) (hm_pos y₂)) heq]
      dsimp only [φ]; push_cast
      rw [div_add_div _ _ (Nat.cast_ne_zero.mpr (hm_pos y₁).ne')
        (Nat.cast_ne_zero.mpr (hm_pos y₂).ne')]
      congr 1; ring
    have hφ_le : ∀ y₁ y₂ : G, φ y₁ ≤ φ y₂ ↔ y₁ ≤ y₂ := by
      intro y₁ y₂
      have t1 : (m y₁ * m y₂) • y₁ = ((m y₂ : ℤ) * n y₁) • x₀ := by
        rw [Nat.mul_comm, hscale y₁ (m y₂)]
      dsimp only [φ]
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (hm_pos y₁)) (Nat.cast_pos.mpr (hm_pos y₂)),
        ← nsmul_le_nsmul_iff_of_total htotal (Nat.mul_pos (hm_pos y₁) (hm_pos y₂)) y₁ y₂,
        t1, hscale y₂ (m y₁), zsmul_le_zsmul_iff_of_pos hx₀]
      norm_cast; rw [mul_comm (n y₁) (m y₂), mul_comm (n y₂) (m y₁)]
    have hφ_inj : Function.Injective φ := fun a b hab ↦
      le_antisymm ((hφ_le a b).1 hab.le) ((hφ_le b a).1 hab.ge)
    let φHom : G →+ ℚ := ⟨⟨φ, hφ_zero⟩, hφ_add⟩
    refine ⟨φHom.range, ⟨{
      toEquiv := Equiv.ofBijective (fun g ↦ (⟨φ g, g, rfl⟩ : φHom.range))
        ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (hφ_add _ _)
      map_le_map_iff' := fun {a b} ↦ hφ_le a b }⟩⟩
  · push Not at hnt
    refine ⟨⊥, ⟨{
      toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, left_inv := fun g ↦ (hnt g).symm
      right_inv := fun h ↦ Subtype.ext (AddSubgroup.mem_bot.mp h.2).symm
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_le_map_iff' := fun {a b} ↦ by rw [hnt a, hnt b]; simp }⟩⟩

/-- Converts an order-preserving additive isomorphism `G ≃+o H` to an
`orderedGroupLanguage`-equivalence. -/
def orderedGroupEquivOfOrderAddMonoidIso {G H : Type*} [AddCommGroup G] [Preorder G]
    [AddCommGroup H] [Preorder H] (e : G ≃+o H) :
    @Language.Equiv orderedGroupLanguage G H
      (orderedGroupStructure G) (orderedGroupStructure H) :=
  @Language.Equiv.mk orderedGroupLanguage G H (orderedGroupStructure G) (orderedGroupStructure H)
    e.toEquiv
    (fun {n} fn xs ↦ by
      rcases fn with fn | fn
      · cases fn with
        | one => exact map_zero e | inv => exact map_neg e _ | mul => exact map_add e _ _
      · exact fn.elim)
    (fun {n} R xs ↦ by
      rcases R with R | R
      · exact R.elim
      · cases R; exact map_le_map_iff e)

lemma isOrderedAddMonoidRatSubgroup (H : AddSubgroup ℚ) : IsOrderedAddMonoid H :=
  { add_le_add_left := fun _ _ h c ↦ add_le_add_left (α := ℚ) h c
    add_le_add_right := fun _ _ h c ↦ add_le_add_right (α := ℚ) h c }

private noncomputable def intOrderIsoRatRange : ℤ ≃+o (Int.castAddHom ℚ).range where
  toEquiv := Equiv.ofBijective
    (fun k : ℤ ↦ (⟨(k : ℚ), k, rfl⟩ : (Int.castAddHom ℚ).range))
    ⟨fun _ _ h ↦ Int.cast_injective (congrArg Subtype.val h),
      fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
  map_add' a b := Subtype.ext (Int.cast_add a b)
  map_le_map_iff' := Subtype.mk_le_mk.trans Int.cast_le

private def ratOrderIsoRatTop : ℚ ≃+o (⊤ : AddSubgroup ℚ) where
  toFun q := ⟨q, trivial⟩; invFun q := q.1; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_le_map_iff' := Iff.rfl

end OrderedGroupRankOne

end CombinatorsAndRankOne

/-! ### Section 3: Theorem 4.2 — Geometric Axiomatizability of Ordered Subgroups of $\mathbb{Q}$
-/

section RatSubgroups

/-- Class of `orderedGroupLanguage`-structures isomorphic to an additive subgroup `H ≤ ℚ`. -/
def isIsomorphicToRatSubgroup (M : Type w) [orderedGroupLanguage.Structure M] : Prop :=
  ∃ H : AddSubgroup ℚ,
    Nonempty (@Language.Equiv orderedGroupLanguage M H ‹_› (orderedGroupStructure H))

private abbrev ogVar {k : ℕ} (i : Fin k) : orderedGroupLanguage.Term (Empty ⊕ Fin k) :=
  .var (.inr i)
private abbrev ogLe {k : ℕ} (t₁ t₂ : orderedGroupLanguage.Term (Empty ⊕ Fin k)) :
    orderedGroupLanguage.GeometricFormula ℕ Empty k := .rel leSymb ![t₁, t₂]

private abbrev ogAssocSequent : orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨3, ⊤, .equal (orderedGroupTerm.add (orderedGroupTerm.add (ogVar 0) (ogVar 1)) (ogVar 2))
    (orderedGroupTerm.add (ogVar 0) (orderedGroupTerm.add (ogVar 1) (ogVar 2)))⟩
private abbrev ogZeroAddSequent : orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨1, ⊤, .equal (orderedGroupTerm.add orderedGroupTerm.zero (ogVar 0)) (ogVar 0)⟩
private abbrev ogNegAddSequent : orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨1, ⊤, .equal (orderedGroupTerm.add (orderedGroupTerm.neg (ogVar 0)) (ogVar 0))
    orderedGroupTerm.zero⟩
private abbrev ogCommSequent : orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨2, ⊤, .equal (orderedGroupTerm.add (ogVar 0) (ogVar 1))
    (orderedGroupTerm.add (ogVar 1) (ogVar 0))⟩
private abbrev ogLeReflSequent : orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨1, ⊤, ogLe (ogVar 0) (ogVar 0)⟩
private abbrev ogLeAntisymmSequent : orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨2, ogLe (ogVar 0) (ogVar 1) ⊓ ogLe (ogVar 1) (ogVar 0), .equal (ogVar 0) (ogVar 1)⟩
private abbrev ogLeTransSequent : orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨3, ogLe (ogVar 0) (ogVar 1) ⊓ ogLe (ogVar 1) (ogVar 2), ogLe (ogVar 0) (ogVar 2)⟩
private noncomputable abbrev ogLeTotalSequent : orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨2, ⊤, gOr (ogLe (ogVar 0) (ogVar 1)) (ogLe (ogVar 1) (ogVar 0))⟩
private abbrev ogAddMonoSequent : orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨3, ogLe (ogVar 0) (ogVar 1),
    ogLe (orderedGroupTerm.add (ogVar 2) (ogVar 0)) (orderedGroupTerm.add (ogVar 2) (ogVar 1))⟩
private abbrev ogTorsionFreeSequent (n : ℕ) : orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨1, .equal (orderedGroupTerm.nsmul (n + 1) (ogVar 0)) orderedGroupTerm.zero,
    .equal (ogVar 0) orderedGroupTerm.zero⟩
private noncomputable abbrev ogCommensurableSequent : orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨2, ⊤, gOr (.equal (ogVar 0) orderedGroupTerm.zero)
    (GeometricFormula.iSupAlong encodeNatInt fun p ↦
      .equal (orderedGroupTerm.nsmul (p.1 + 1) (ogVar 1)) (orderedGroupTerm.zsmul p.2 (ogVar 0)))⟩
private abbrev ogOrderRatioLtSequent (n q : ℕ) (m p : ℤ) :
    orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨3, ogLe orderedGroupTerm.zero (ogVar 0) ⊓
      .equal (orderedGroupTerm.nsmul (n + 1) (ogVar 1)) (orderedGroupTerm.zsmul m (ogVar 0)) ⊓
      .equal (orderedGroupTerm.nsmul (q + 1) (ogVar 2)) (orderedGroupTerm.zsmul p (ogVar 0)) ⊓
      ogLe (ogVar 2) (ogVar 1),
    ogLe (ogVar 0) orderedGroupTerm.zero⟩
private noncomputable abbrev ogOrderRatioGeSequent (n q : ℕ) (m p : ℤ) :
    orderedGroupLanguage.GeometricSequent ℕ :=
  ⟨3, ogLe orderedGroupTerm.zero (ogVar 0) ⊓
      .equal (orderedGroupTerm.nsmul (n + 1) (ogVar 1)) (orderedGroupTerm.zsmul m (ogVar 0)) ⊓
      .equal (orderedGroupTerm.nsmul (q + 1) (ogVar 2)) (orderedGroupTerm.zsmul p (ogVar 0)),
    gOr (ogLe (ogVar 0) orderedGroupTerm.zero) (ogLe (ogVar 2) (ogVar 1))⟩

/-- Countable infinitary geometric theory of ordered subgroups of `ℚ` in `orderedGroupLanguage`.
-/
@[no_expose]
noncomputable def ratSubgroupGeomTheory : GeometricTheory orderedGroupLanguage ℕ :=
  {ogAssocSequent, ogZeroAddSequent, ogNegAddSequent, ogCommSequent, ogLeReflSequent,
    ogLeAntisymmSequent, ogLeTransSequent, ogLeTotalSequent, ogAddMonoSequent,
    ogCommensurableSequent} ∪ Set.range ogTorsionFreeSequent ∪
  { s | ∃ (n q : ℕ) (m p : ℤ),
      m * (q + 1 : ℤ) < (n + 1 : ℤ) * p ∧ s = ogOrderRatioLtSequent n q m p } ∪
  { s | ∃ (n q : ℕ) (m p : ℤ),
      (n + 1 : ℤ) * p ≤ m * (q + 1 : ℤ) ∧ s = ogOrderRatioGeSequent n q m p }

private lemma ratSubgroup_nsmul_eq {H : AddSubgroup ℚ} {k : ℕ} {z : ℤ} {a x : H}
    (h : k • a = z • x) : (k : ℚ) * (a : ℚ) = (z : ℚ) * (x : ℚ) := by
  simpa [nsmul_eq_mul, zsmul_eq_mul] using congrArg Subtype.val h

private lemma ratSubgroupGeomTheory_realize_addSubgroup (H : AddSubgroup ℚ) :
    @GeometricTheory.Realize orderedGroupLanguage ℕ ratSubgroupGeomTheory H
      (orderedGroupStructure H) := by
  let _ : orderedGroupLanguage.Structure H := orderedGroupStructure H
  intro s hs
  simp only [ratSubgroupGeomTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range, Set.mem_ofPred_eq] at hs
  rcases hs with (((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨n, rfl⟩) |
    ⟨n, q, m, p, hlt, rfl⟩) | ⟨n, q, m, p, hle, rfl⟩
  · intro xs _; simp [add_assoc]
  · intro xs _; simp
  · intro xs _; simp
  · intro xs _; simp [add_comm]
  · intro xs _; simp [ogLe, GeometricFormula.realize_rel]
  · intro xs hxs; simp only [GeometricFormula.realize_inf, ogLe, GeometricFormula.realize_rel,
      relMap_orderedGroup_le, GeometricFormula.realize_equal] at *
    exact le_antisymm hxs.1 hxs.2
  · intro xs hxs; simp only [GeometricFormula.realize_inf, ogLe, GeometricFormula.realize_rel,
      relMap_orderedGroup_le] at *
    exact le_trans hxs.1 hxs.2
  · intro xs _
    simp only [realize_gOr, ogLe, GeometricFormula.realize_rel, relMap_orderedGroup_le]
    exact le_total _ _
  · intro xs hxs; simp only [ogLe, GeometricFormula.realize_rel, relMap_orderedGroup_le] at *
    exact add_le_add_right (α := ℚ) hxs (xs 2)
  · intro xs _
    simp only [realize_gOr, GeometricFormula.realize_equal, Term.realize_var, Sum.elim_inr,
      orderedGroupTerm.realize_zero, GeometricFormula.realize_iSupAlong encodeNatInt_inj,
      orderedGroupTerm.realize_nsmul, orderedGroupTerm.realize_zsmul]
    by_cases hx0 : xs 0 = 0
    · exact Or.inl hx0
    · right
      have hx_q : ((xs 0 : H) : ℚ) ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
      let r : ℚ := ((xs 1 : H) : ℚ) / ((xs 0 : H) : ℚ)
      have hd : r.den - 1 + 1 = r.den := Nat.sub_add_cancel r.den_nz.bot_lt
      refine ⟨(r.den - 1, r.num), Subtype.ext ?_⟩
      dsimp only; rw [hd]
      simp only [AddSubmonoidClass.coe_nsmul, AddSubgroupClass.coe_zsmul,
        nsmul_eq_mul, zsmul_eq_mul]
      calc (r.den : ℚ) * (xs 1 : ℚ) = (r.den : ℚ) * (r * (xs 0 : ℚ)) := by
            dsimp only [r]; rw [div_mul_cancel₀ _ hx_q]
        _ = (r.num : ℚ) * (xs 0 : ℚ) := by
            rw [← mul_assoc, mul_comm (r.den : ℚ) r, Rat.mul_den_eq_num]
  · intro xs hxs
    simp only [GeometricFormula.realize_equal, orderedGroupTerm.realize_nsmul, Term.realize_var,
      Sum.elim_inr, orderedGroupTerm.realize_zero] at hxs ⊢
    have hq : ((n + 1 : ℕ) : ℚ) * (xs 0 : ℚ) = 0 := by
      simpa [nsmul_eq_mul] using congrArg Subtype.val hxs
    exact Subtype.ext
      ((mul_eq_zero.1 hq).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)))
  · intro xs hxs
    simp only [GeometricFormula.realize_inf, ogLe, GeometricFormula.realize_rel,
      relMap_orderedGroup_le, GeometricFormula.realize_equal, orderedGroupTerm.realize_nsmul,
      orderedGroupTerm.realize_zsmul, Term.realize_var, Sum.elim_inr] at hxs ⊢
    rcases hxs with ⟨⟨⟨_, ha⟩, hb⟩, hba⟩
    change (xs 0 : ℚ) ≤ 0; by_contra! hgt
    exact not_lt_of_ge hba (rat_cross_lt hgt (Nat.succ_pos n) (Nat.succ_pos q)
      (ratSubgroup_nsmul_eq ha) (ratSubgroup_nsmul_eq hb) hlt)
  · intro xs hxs
    simp only [GeometricFormula.realize_inf, ogLe, GeometricFormula.realize_rel,
      relMap_orderedGroup_le, GeometricFormula.realize_equal, orderedGroupTerm.realize_nsmul,
      orderedGroupTerm.realize_zsmul, Term.realize_var, Sum.elim_inr, realize_gOr] at hxs ⊢
    rcases hxs with ⟨⟨_, ha⟩, hb⟩
    by_cases hgt : (0 : ℚ) < (xs 0 : ℚ)
    · exact Or.inr (rat_cross_le hgt (Nat.succ_pos n) (Nat.succ_pos q)
        (ratSubgroup_nsmul_eq ha) (ratSubgroup_nsmul_eq hb) hle)
    · exact Or.inl (le_of_not_gt hgt)

/-- A structure `M` in `orderedGroupLanguage` models `ratSubgroupGeomTheory` if and only if
`M` is isomorphic to an ordered subgroup of `ℚ`. -/
theorem realize_ratSubgroupGeomTheory_iff (M : Type w) [S : orderedGroupLanguage.Structure M] :
    ratSubgroupGeomTheory.Realize M ↔ isIsomorphicToRatSubgroup M := by
  constructor
  · intro hM
    let _ : Zero M := zeroOfStructure M; let _ : Neg M := negOfStructure M
    let _ : Add M := addOfStructure M; let _ : LE M := orderedGroupLeOfStructure M
    have hS : orderedGroupStructure M = S := orderedGroupStructure_ofStructure M
    have hM' : @GeometricTheory.Realize orderedGroupLanguage ℕ ratSubgroupGeomTheory M
        (orderedGroupStructure M) := hS.symm ▸ hM
    let _ : orderedGroupLanguage.Structure M := orderedGroupStructure M
    have hmem : ∀ s ∈ ({ogAssocSequent, ogZeroAddSequent, ogNegAddSequent, ogCommSequent,
        ogLeReflSequent, ogLeAntisymmSequent, ogLeTransSequent, ogLeTotalSequent,
        ogAddMonoSequent, ogCommensurableSequent} : Set _), s.Realize M :=
      fun s hs ↦ hM' s (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hs)))
    let instGrp : AddCommGroup M :=
      { AddGroup.ofLeftAxioms
          (fun a b c ↦ by
            have h := hmem ogAssocSequent (by simp) ![a, b, c] trivial; simpa using h)
          (fun a ↦ by have h := hmem ogZeroAddSequent (by simp) ![a] trivial; simpa using h)
          (fun a ↦ by have h := hmem ogNegAddSequent (by simp) ![a] trivial; simpa using h) with
        add_comm := fun a b ↦ by
          have h := hmem ogCommSequent (by simp) ![a, b] trivial; simpa using h }
    let instPO : PartialOrder M :=
      { le := (· ≤ ·)
        le_refl := fun a ↦ by
          have h := hmem ogLeReflSequent (by simp) ![a] trivial
          simpa [ogLe, GeometricFormula.realize_rel] using h
        le_antisymm := fun a b hab hba ↦ by
          have h := hmem ogLeAntisymmSequent (by simp) ![a, b]
            ⟨by simpa [ogLe, GeometricFormula.realize_rel] using hab,
             by simpa [ogLe, GeometricFormula.realize_rel] using hba⟩
          simpa using h
        le_trans := fun a b c hab hbc ↦ by
          have h := hmem ogLeTransSequent (by simp) ![a, b, c]
            ⟨by simpa [ogLe, GeometricFormula.realize_rel] using hab,
             by simpa [ogLe, GeometricFormula.realize_rel] using hbc⟩
          simpa [ogLe, GeometricFormula.realize_rel] using h }
    have htotal : ∀ a b : M, a ≤ b ∨ b ≤ a := fun a b ↦ by
      have h := hmem ogLeTotalSequent (by simp) ![a, b] trivial
      simpa [realize_gOr, ogLe, GeometricFormula.realize_rel] using h
    have hmono : @IsOrderedAddMonoid M instGrp.toAddCommMonoid instPO.toPreorder :=
      let hL : ∀ a b : M, a ≤ b → ∀ c : M, c + a ≤ c + b := fun a b hab c ↦ by
        have h := hmem ogAddMonoSequent (by simp) ![a, b, c]
          (by simpa [ogLe, GeometricFormula.realize_rel] using hab)
        simpa [ogLe, GeometricFormula.realize_rel] using h
      { add_le_add_right := hL
        add_le_add_left := fun a b hab c ↦ by
          rw [instGrp.add_comm a c, instGrp.add_comm b c]; exact hL a b hab c }
    let _ : AddCommGroup M := instGrp
    have hcomm : ∀ x y : M, x ≠ 0 → ∃ (m : ℕ) (n : ℤ), 0 < m ∧ m • y = n • x := by
      intro x y hx
      have h := hmem ogCommensurableSequent (by simp) ![x, y] trivial
      simp only [realize_gOr, GeometricFormula.realize_equal, Term.realize_var, Sum.elim_inr,
        orderedGroupTerm.realize_zero, GeometricFormula.realize_iSupAlong encodeNatInt_inj,
        orderedGroupTerm.realize_nsmul, orderedGroupTerm.realize_zsmul] at h
      rcases h with rfl | ⟨⟨m, n⟩, hmn⟩
      · exact absurd rfl hx
      · exact ⟨m + 1, n, Nat.succ_pos m, hmn⟩
    obtain ⟨H, ⟨e⟩⟩ := @exists_addSubgroupRat_orderIso M instGrp instPO hmono htotal hcomm
    exact ⟨H, ⟨hS ▸ @orderedGroupEquivOfOrderAddMonoidIso M H instGrp instPO.toPreorder _ _ e⟩⟩
  · rintro ⟨H, ⟨e⟩⟩
    let _ : orderedGroupLanguage.Structure H := orderedGroupStructure H
    exact (ratSubgroupGeomTheory.realize_equiv e).2 (ratSubgroupGeomTheory_realize_addSubgroup H)

/-- **Theorem 4.2 (`arXiv:2409.08682v1`, `main.tex:500-511`)**: The class of ordered groups
isomorphic to an additive subgroup of `ℚ` is geometrically axiomatizable in
`orderedGroupLanguage`. -/
theorem isGeometricAxiomatizable_ratSubgroups :
    orderedGroupLanguage.IsGeometricAxiomatizable ℕ isIsomorphicToRatSubgroup.{w} :=
  ⟨ratSubgroupGeomTheory, fun M _ ↦ (realize_ratSubgroupGeomTheory_iff M).symm⟩

/-- Positive witness for Theorem 4.2: `ℤ` is isomorphic to an ordered subgroup of `ℚ`. -/
theorem isIsomorphicToRatSubgroup_int : @isIsomorphicToRatSubgroup ℤ (orderedGroupStructure ℤ) :=
  ⟨(Int.castAddHom ℚ).range, ⟨orderedGroupEquivOfOrderAddMonoidIso intOrderIsoRatRange⟩⟩

/-- Positive witness for Theorem 4.2: `ℚ` itself is in `isIsomorphicToRatSubgroup`. -/
theorem isIsomorphicToRatSubgroup_rat : @isIsomorphicToRatSubgroup ℚ (orderedGroupStructure ℚ) :=
  ⟨⊤, ⟨orderedGroupEquivOfOrderAddMonoidIso ratOrderIsoRatTop⟩⟩

/-- Negative witness for Theorem 4.2: `ℤ ×ₗ ℤ` is not isomorphic to any subgroup of `ℚ`. -/
theorem not_isIsomorphicToRatSubgroup_intLexInt :
    ¬ @isIsomorphicToRatSubgroup (ℤ ×ₗ ℤ) (orderedGroupStructure (ℤ ×ₗ ℤ)) := by
  let _ : orderedGroupLanguage.Structure (ℤ ×ₗ ℤ) := orderedGroupStructure (ℤ ×ₗ ℤ)
  intro h
  have hmod := (realize_ratSubgroupGeomTheory_iff (ℤ ×ₗ ℤ)).2 h
  have hcomm := hmod ogCommensurableSequent
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (by simp))))
    ![toLex (0, 1), toLex (1, 0)] trivial
  simp only [realize_gOr, GeometricFormula.realize_equal, Term.realize_var, Sum.elim_inr,
    orderedGroupTerm.realize_zero, GeometricFormula.realize_iSupAlong encodeNatInt_inj,
    orderedGroupTerm.realize_nsmul, orderedGroupTerm.realize_zsmul] at hcomm
  rcases hcomm with h0 | ⟨⟨m, n⟩, hmn⟩
  · have := congrArg (fun p : ℤ ×ₗ ℤ ↦ (ofLex p).2) h0; norm_num at this
  · have h1 := congrArg (fun p : ℤ ×ₗ ℤ ↦ (ofLex p).1) hmn
    simp only [nsmul_eq_mul, zsmul_eq_mul] at h1
    change ((m + 1 : ℕ) : ℤ) * 1 = n * 0 at h1; omega

end RatSubgroups

/-! ### Section 4: Theorem 4.3 — Positive Sharp Theorem for $Perf^{\mathbb{Q}}$ -/

section PerfQ

/-- Class of `mvLanguage`-structures isomorphic to `MVAlgebra.Delta H` for some `H ≤ ℚ`
(including `Delta ⊥ ≃_MV Bool`). -/
def isInPerfQ (A : Type w) [mvLanguage.Structure A] : Prop :=
  ∃ H : AddSubgroup ℚ,
    let _ : IsOrderedAddMonoid H := isOrderedAddMonoidRatSubgroup H
    Nonempty (@Language.Equiv mvLanguage A (MVAlgebra.Delta H) ‹_›
      (mvStructure (MVAlgebra.Delta H)))

/-- Class of `mvLanguage`-structures isomorphic to `MVAlgebra.Delta H` for some nontrivial
`H ≤ ℚ` (`Perf^ℚ_{>0}`). -/
def isInPerfQPos (A : Type w) [mvLanguage.Structure A] : Prop :=
  ∃ H : AddSubgroup ℚ, Nontrivial H ∧
    let _ : IsOrderedAddMonoid H := isOrderedAddMonoidRatSubgroup H
    Nonempty (@Language.Equiv mvLanguage A (MVAlgebra.Delta H) ‹_›
      (mvStructure (MVAlgebra.Delta H)))

private lemma orderAddMonoidIso_map_inf {G : Type u} {H : Type v}
    [AddCommGroup G] [Lattice G] [AddCommGroup H] [Lattice H] (e : G ≃+o H) (a b : G) :
    e (a ⊓ b) = e a ⊓ e b :=
  le_antisymm (le_inf (e.toOrderIso.monotone inf_le_left) (e.toOrderIso.monotone inf_le_right))
    (by
      rw [← e.apply_symm_apply (e a ⊓ e b), map_le_map_iff e]
      exact le_inf ((e.toOrderIso.symm_apply_le).mpr inf_le_left)
        ((e.toOrderIso.symm_apply_le).mpr inf_le_right))

theorem delta_nonneg_of_iso {G H : Type*}
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [Lattice H] (e : G ≃+o H)
    (x : MVAlgebra.Delta G) : (0 : LexLatticeProd ℤ H) ≤ ⟨x.fst, e x.snd⟩ :=
  LexLatticeProd.le_iff.mpr <| (MVAlgebra.Delta.dichotomy x).elim
    (fun ⟨h0, hs⟩ ↦ Or.inr ⟨h0.symm, by
      change 0 ≤ e x.snd; rw [← map_zero e]; exact (map_le_map_iff e).mpr hs⟩)
    (fun ⟨h1, _⟩ ↦ Or.inl (by rw [h1]; exact zero_lt_one))

theorem delta_le_unit_of_iso {G H : Type*}
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [Lattice H] (e : G ≃+o H)
    (x : MVAlgebra.Delta G) : (⟨x.fst, e x.snd⟩ : LexLatticeProd ℤ H) ≤ ⟨1, 0⟩ :=
  LexLatticeProd.le_iff.mpr <| (MVAlgebra.Delta.dichotomy x).elim
    (fun ⟨h0, _⟩ ↦ Or.inl (by rw [h0]; exact zero_lt_one))
    (fun ⟨h1, hs⟩ ↦ Or.inr ⟨h1, by
      change e x.snd ≤ 0; rw [← map_zero e]; exact (map_le_map_iff e).mpr hs⟩)

/-- Universe-polymorphic functoriality of `MVAlgebra.Delta` along an `OrderAddMonoidIso`. -/
def mvEquivDeltaOfOrderAddMonoidIso {G : Type u} {H : Type v}
    [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [Lattice H] [IsOrderedAddMonoid H] (e : G ≃+o H) :
    MVEquiv (MVAlgebra.Delta G) (MVAlgebra.Delta H) :=
  let φ : LexLatticeProd ℤ G → LexLatticeProd ℤ H := fun p ↦ ⟨p.fst, e p.snd⟩
  have hinf : ∀ p q : LexLatticeProd ℤ G, φ (p ⊓ q) = φ p ⊓ φ q := fun p q ↦ by
    rcases lt_trichotomy p.fst q.fst with hlt | heq | hgt
    · rw [LexLatticeProd.inf_of_lt hlt]; exact (LexLatticeProd.inf_of_lt (p := φ p) hlt).symm
    · cases p; cases q; dsimp only at heq; subst heq
      simp only [φ, LexLatticeProd.inf_same, orderAddMonoidIso_map_inf]
    · rw [LexLatticeProd.inf_of_gt hgt]; exact (LexLatticeProd.inf_of_gt (p := φ p) hgt).symm
  { toFun := fun x ↦ ⟨⟨⟨x.fst, e x.snd⟩, delta_nonneg_of_iso e x, delta_le_unit_of_iso e x⟩⟩
    invFun := fun y ↦
      ⟨⟨⟨y.fst, e.symm y.snd⟩, delta_nonneg_of_iso e.symm y, delta_le_unit_of_iso e.symm y⟩⟩
    left_inv := fun x ↦ MVAlgebra.Delta.ext_coords rfl (e.symm_apply_apply x.snd)
    right_inv := fun y ↦ MVAlgebra.Delta.ext_coords rfl (e.apply_symm_apply y.snd)
    map_mvZero' := MVAlgebra.Delta.ext_coords rfl (map_zero e)
    map_mvNeg' := fun x ↦ MVAlgebra.Delta.ext_coords rfl (by
      change e (0 - x.snd) = 0 - e x.snd; rw [map_sub, map_zero])
    map_mvAdd' := fun x y ↦ by
      apply MVAlgebra.Delta.ext; apply UnitIntervalPseudoMV.ext
      change φ (MVAlgebra.mvAdd x y).val.val = (φ x.val.val + φ y.val.val) ⊓ ⟨1, 0⟩
      rw [MVAlgebra.Delta.val_mvAdd, hinf]
      exact congrArg₂ (· ⊓ ·) (LexLatticeProd.ext rfl (map_add e _ _))
        (LexLatticeProd.ext rfl (map_zero e)) }

private abbrev mvVar {k : ℕ} (i : Fin k) : mvLanguage.Term (Empty ⊕ Fin k) := .var (.inr i)
private abbrev mvAssocSequent : mvLanguage.GeometricSequent ℕ :=
  ⟨3, ⊤, .equal (mvTerm.add (mvTerm.add (mvVar 0) (mvVar 1)) (mvVar 2))
    (mvTerm.add (mvVar 0) (mvTerm.add (mvVar 1) (mvVar 2)))⟩
private abbrev mvCommSequent : mvLanguage.GeometricSequent ℕ :=
  ⟨2, ⊤, .equal (mvTerm.add (mvVar 0) (mvVar 1)) (mvTerm.add (mvVar 1) (mvVar 0))⟩
private abbrev mvAddZeroSequent : mvLanguage.GeometricSequent ℕ :=
  ⟨1, ⊤, .equal (mvTerm.add (mvVar 0) mvTerm.zero) (mvVar 0)⟩
private abbrev mvNegNegSequent : mvLanguage.GeometricSequent ℕ :=
  ⟨1, ⊤, .equal (mvTerm.neg (mvTerm.neg (mvVar 0))) (mvVar 0)⟩
private abbrev mvAddNegZeroSequent : mvLanguage.GeometricSequent ℕ :=
  ⟨1, ⊤, .equal (mvTerm.add (mvVar 0) mvTerm.one) mvTerm.one⟩
private abbrev mvLukasiewiczSequent : mvLanguage.GeometricSequent ℕ :=
  ⟨2, ⊤, .equal (mvTerm.add (mvTerm.neg (mvTerm.add (mvTerm.neg (mvVar 0)) (mvVar 1))) (mvVar 1))
    (mvTerm.add (mvTerm.neg (mvTerm.add (mvTerm.neg (mvVar 1)) (mvVar 0))) (mvVar 0))⟩
private abbrev mvVCSequent : mvLanguage.GeometricSequent ℕ :=
  ⟨1, ⊤, .equal (mvTerm.mul (mvTerm.add (mvVar 0) (mvVar 0)) (mvTerm.add (mvVar 0) (mvVar 0)))
    (mvTerm.add (mvTerm.mul (mvVar 0) (mvVar 0)) (mvTerm.mul (mvVar 0) (mvVar 0)))⟩
private abbrev mvNontrivialSequent : mvLanguage.GeometricSequent ℕ :=
  ⟨0, .equal mvTerm.zero mvTerm.one, ⊥⟩
private noncomputable abbrev mvChainSequent : mvLanguage.GeometricSequent ℕ :=
  ⟨2, ⊤, gOr (.equal (mvTerm.sub (mvVar 0) (mvVar 1)) mvTerm.zero)
    (.equal (mvTerm.sub (mvVar 1) (mvVar 0)) mvTerm.zero)⟩
private noncomputable abbrev mvRadicalCommSequent : mvLanguage.GeometricSequent ℕ :=
  ⟨2, .equal (mvTerm.mul (mvVar 0) (mvVar 0)) mvTerm.zero ⊓
      .equal (mvTerm.mul (mvVar 1) (mvVar 1)) mvTerm.zero,
    gOr (.equal (mvVar 0) mvTerm.zero) (gOr (.equal (mvVar 1) mvTerm.zero)
      (GeometricFormula.iSupAlong encodeNatNat fun p ↦
        .equal (mvTerm.nsmul (p.1 + 1) (mvVar 0)) (mvTerm.nsmul (p.2 + 1) (mvVar 1))))⟩
private abbrev mvOrderRatioLtSequent (m n p q : ℕ) : mvLanguage.GeometricSequent ℕ :=
  ⟨3, .equal (mvTerm.mul (mvVar 0) (mvVar 0)) mvTerm.zero ⊓
      .equal (mvTerm.mul (mvVar 1) (mvVar 1)) mvTerm.zero ⊓
      .equal (mvTerm.mul (mvVar 2) (mvVar 2)) mvTerm.zero ⊓
      .equal (mvTerm.nsmul (n + 1) (mvVar 1)) (mvTerm.nsmul (m + 1) (mvVar 0)) ⊓
      .equal (mvTerm.nsmul (q + 1) (mvVar 2)) (mvTerm.nsmul (p + 1) (mvVar 0)) ⊓
      .equal (mvTerm.sub (mvVar 2) (mvVar 1)) mvTerm.zero,
    .equal (mvVar 0) mvTerm.zero⟩
private noncomputable abbrev mvOrderRatioGeSequent (m n p q : ℕ) :
    mvLanguage.GeometricSequent ℕ :=
  ⟨3, .equal (mvTerm.mul (mvVar 0) (mvVar 0)) mvTerm.zero ⊓
      .equal (mvTerm.mul (mvVar 1) (mvVar 1)) mvTerm.zero ⊓
      .equal (mvTerm.mul (mvVar 2) (mvVar 2)) mvTerm.zero ⊓
      .equal (mvTerm.nsmul (n + 1) (mvVar 1)) (mvTerm.nsmul (m + 1) (mvVar 0)) ⊓
      .equal (mvTerm.nsmul (q + 1) (mvVar 2)) (mvTerm.nsmul (p + 1) (mvVar 0)),
    gOr (.equal (mvVar 0) mvTerm.zero) (.equal (mvTerm.sub (mvVar 2) (mvVar 1)) mvTerm.zero)⟩

/-- Countable infinitary geometric theory axiomatizing `Perf^ℚ` in `mvLanguage`. -/
@[no_expose]
noncomputable def perfQGeomTheory : GeometricTheory mvLanguage ℕ :=
  {mvAssocSequent, mvCommSequent, mvAddZeroSequent, mvNegNegSequent, mvAddNegZeroSequent,
    mvLukasiewiczSequent, mvVCSequent, mvNontrivialSequent, mvChainSequent,
    mvRadicalCommSequent} ∪
  { s | ∃ m n p q : ℕ,
      (m + 1) * (q + 1) < (n + 1) * (p + 1) ∧ s = mvOrderRatioLtSequent m n p q } ∪
  { s | ∃ m n p q : ℕ,
      (n + 1) * (p + 1) ≤ (m + 1) * (q + 1) ∧ s = mvOrderRatioGeSequent m n p q }

private lemma delta_infinitesimal_coords {H : Type*} [AddCommGroup H] [Lattice H]
    [IsOrderedAddMonoid H] {x : MVAlgebra.Delta H} (hx : MVAlgebra.mvMul x x = MVAlgebra.mvZero) :
    x.fst = 0 ∧ 0 ≤ x.snd := by
  have hfst : x.fst = 0 := MVAlgebra.Delta.mem_radical_iff.mp
    (MVAlgebra.Delta.isPerfect.isInVC.mem_radical_iff_mvMul_self_eq_zero.mpr hx)
  exact ⟨hfst, (MVAlgebra.Delta.dichotomy x).elim And.right
    fun h ↦ absurd (hfst.symm.trans h.1) (by decide)⟩

private lemma delta_nsmul_eq_rat (H : AddSubgroup ℚ) [IsOrderedAddMonoid H]
    {a b : MVAlgebra.Delta H} (ha : MVAlgebra.mvMul a a = MVAlgebra.mvZero)
    (hb : MVAlgebra.mvMul b b = MVAlgebra.mvZero) {k l : ℕ}
    (heq : MVAlgebra.mvNSMul k a = MVAlgebra.mvNSMul l b) :
    (k : ℚ) * (a.snd : ℚ) = ((l : ℤ) : ℚ) * (b.snd : ℚ) := by
  obtain ⟨hfa, hsa⟩ := delta_infinitesimal_coords ha
  obtain ⟨hfb, hsb⟩ := delta_infinitesimal_coords hb
  have ha' : a = MVAlgebra.Delta.ofZero hsa := MVAlgebra.Delta.ext_coords hfa rfl
  have hb' : b = MVAlgebra.Delta.ofZero hsb := MVAlgebra.Delta.ext_coords hfb rfl
  rw [ha', hb', MVAlgebra.Delta.mvNSMul_ofZero, MVAlgebra.Delta.mvNSMul_ofZero,
    MVAlgebra.Delta.ofZero_inj] at heq
  simpa [nsmul_eq_mul] using congrArg Subtype.val heq

private lemma delta_snd_pos_of_ne_zero (H : AddSubgroup ℚ) [IsOrderedAddMonoid H]
    {x : MVAlgebra.Delta H} (hx : MVAlgebra.mvMul x x = MVAlgebra.mvZero)
    (hne : x ≠ MVAlgebra.mvZero) : (0 : ℚ) < (x.snd : ℚ) :=
  lt_of_le_of_ne (delta_infinitesimal_coords hx).2
    (fun h ↦ hne
      (MVAlgebra.Delta.ext_coords (delta_infinitesimal_coords hx).1 (Subtype.ext h.symm)))

private lemma delta_sub_eq_zero_iff_snd_le (H : AddSubgroup ℚ) [IsOrderedAddMonoid H]
    {x y : MVAlgebra.Delta H} (hx : MVAlgebra.mvMul x x = MVAlgebra.mvZero)
    (hy : MVAlgebra.mvMul y y = MVAlgebra.mvZero) :
    MVAlgebra.mvSub x y = MVAlgebra.mvZero ↔ (x.snd : ℚ) ≤ (y.snd : ℚ) := by
  obtain ⟨hfx, hsx⟩ := delta_infinitesimal_coords hx
  obtain ⟨hfy, hsy⟩ := delta_infinitesimal_coords hy
  have hx' : x = MVAlgebra.Delta.ofZero hsx := MVAlgebra.Delta.ext_coords hfx rfl
  have hy' : y = MVAlgebra.Delta.ofZero hsy := MVAlgebra.Delta.ext_coords hfy rfl
  rw [← MVAlgebra.mvLe_iff_mvSub_eq_zero, hx', hy', MVAlgebra.Delta.mvLe_iff_le,
    MVAlgebra.Delta.ofZero_le_ofZero_iff hsx hsy]
  rfl

private lemma delta_realize_perfQGeomTheory (H : AddSubgroup ℚ) [IsOrderedAddMonoid H] :
    @GeometricTheory.Realize mvLanguage ℕ perfQGeomTheory (MVAlgebra.Delta H)
      (mvStructure (MVAlgebra.Delta H)) := by
  let _ : mvLanguage.Structure (MVAlgebra.Delta H) := mvStructure (MVAlgebra.Delta H)
  intro s hs
  simp only [perfQGeomTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hs
  rcases hs with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
    ⟨m, n, p, q, hlt, rfl⟩) | ⟨m, n, p, q, hle, rfl⟩
  · intro xs _; simp [MVAlgebra.mvAdd_assoc]
  · intro xs _; simp [MVAlgebra.mvAdd_comm]
  · intro xs _; simp
  · intro xs _; simp
  · intro xs _; simp
  · intro xs _; simp [MVAlgebra.lukasiewicz]
  · intro xs _; simp only [GeometricFormula.realize_equal, mvTerm.realize_mul, mvTerm.realize_add,
      Term.realize_var, Sum.elim_inr]; exact MVAlgebra.Delta.isPerfect.isInVC _
  · intro xs h0; simp only [GeometricFormula.realize_equal, mvTerm.realize_zero,
      mvTerm.realize_one] at h0
    exact (MVAlgebra.nontrivial_iff_mvOne_ne_mvZero.mp
      MVAlgebra.Delta.isPerfect.nontrivial) h0.symm
  · intro xs _; simp only [realize_gOr, GeometricFormula.realize_equal, mvTerm.realize_sub,
      mvTerm.realize_zero, Term.realize_var, Sum.elim_inr, ← MVAlgebra.mvLe_iff_mvSub_eq_zero]
    exact MVAlgebra.Delta.isMVChain_of_linearOrder.2 _ _
  · intro xs hxs
    simp only [GeometricFormula.realize_inf, GeometricFormula.realize_equal, mvTerm.realize_mul,
      mvTerm.realize_zero, Term.realize_var, Sum.elim_inr, realize_gOr,
      GeometricFormula.realize_iSupAlong encodeNatNat_inj, mvTerm.realize_nsmul] at hxs ⊢
    by_cases h0 : xs 0 = MVAlgebra.mvZero; · exact Or.inl h0
    by_cases h1 : xs 1 = MVAlgebra.mvZero; · exact Or.inr (Or.inl h1)
    right; right
    have hpos₀ := delta_snd_pos_of_ne_zero H hxs.1 h0
    have hpos₁ := delta_snd_pos_of_ne_zero H hxs.2 h1
    let r : ℚ := ((xs 0).snd : ℚ) / ((xs 1).snd : ℚ)
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr (div_pos hpos₀ hpos₁)
    have hd : r.den - 1 + 1 = r.den := Nat.sub_add_cancel r.den_nz.bot_lt
    have hn : r.num.natAbs - 1 + 1 = r.num.natAbs :=
      Nat.sub_add_cancel (Int.natAbs_pos.mpr hnum_pos.ne')
    refine ⟨(r.den - 1, r.num.natAbs - 1), ?_⟩
    have hx₀ : xs 0 = MVAlgebra.Delta.ofZero (delta_infinitesimal_coords hxs.1).2 :=
      MVAlgebra.Delta.ext_coords (delta_infinitesimal_coords hxs.1).1 rfl
    have hx₁ : xs 1 = MVAlgebra.Delta.ofZero (delta_infinitesimal_coords hxs.2).2 :=
      MVAlgebra.Delta.ext_coords (delta_infinitesimal_coords hxs.2).1 rfl
    conv_lhs => rw [hx₀]
    conv_rhs => rw [hx₁]
    rw [MVAlgebra.Delta.mvNSMul_ofZero, MVAlgebra.Delta.mvNSMul_ofZero,
      MVAlgebra.Delta.ofZero_inj]
    apply Subtype.ext; dsimp only; rw [hd, hn]
    simp only [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul]
    have hr : (r.den : ℚ) * r = (r.num.natAbs : ℚ) := by
      have habs : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
      rw [habs, mul_comm, Rat.mul_den_eq_num]
    calc (r.den : ℚ) * ((xs 0).snd : ℚ) = (r.den : ℚ) * (r * ((xs 1).snd : ℚ)) := by
          dsimp only [r]; rw [div_mul_cancel₀ _ hpos₁.ne']
      _ = (r.num.natAbs : ℚ) * ((xs 1).snd : ℚ) := by rw [← mul_assoc, hr]
  · intro xs hxs
    simp only [GeometricFormula.realize_inf, GeometricFormula.realize_equal, mvTerm.realize_mul,
      mvTerm.realize_nsmul, mvTerm.realize_sub, mvTerm.realize_zero, Term.realize_var,
      Sum.elim_inr] at hxs ⊢
    rcases hxs with ⟨⟨⟨⟨⟨hx0, hx1⟩, hx2⟩, ha⟩, hb⟩, hba⟩
    by_contra hx_ne
    exact not_lt_of_ge ((delta_sub_eq_zero_iff_snd_le H hx2 hx1).1 hba)
      (rat_cross_lt (delta_snd_pos_of_ne_zero H hx0 hx_ne) (Nat.succ_pos n) (Nat.succ_pos q)
        (delta_nsmul_eq_rat H hx1 hx0 ha) (delta_nsmul_eq_rat H hx2 hx0 hb)
        (by exact_mod_cast hlt))
  · intro xs hxs
    simp only [GeometricFormula.realize_inf, GeometricFormula.realize_equal, mvTerm.realize_mul,
      mvTerm.realize_nsmul, mvTerm.realize_sub, mvTerm.realize_zero, Term.realize_var,
      Sum.elim_inr, realize_gOr] at hxs ⊢
    rcases hxs with ⟨⟨⟨⟨hx0, hx1⟩, hx2⟩, ha⟩, hb⟩
    by_cases h0 : xs 0 = MVAlgebra.mvZero
    · exact Or.inl h0
    · exact Or.inr ((delta_sub_eq_zero_iff_snd_le H hx2 hx1).2
        (rat_cross_le (delta_snd_pos_of_ne_zero H hx0 h0) (Nat.succ_pos n) (Nat.succ_pos q)
          (delta_nsmul_eq_rat H hx1 hx0 ha) (delta_nsmul_eq_rat H hx2 hx0 hb)
          (by exact_mod_cast hle)))

private lemma add_neg_sup_zero {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    (g : G) : g + ((-g) ⊔ 0) = g ⊔ 0 := by
  apply le_antisymm
  · have hle : (-g) ⊔ 0 ≤ -g + (g ⊔ 0) := sup_le (by simp) (by simp)
    simpa [add_neg_cancel_left] using add_le_add_right hle g
  · exact sup_le (by simp)
      (by simpa [add_neg_cancel] using add_le_add_right (le_sup_left : -g ≤ _) g)

private lemma isInPerfQ_of_mvModel (A : Type w) [MVAlgebra A] (hVC : MVAlgebra.IsInVC A)
    (hchain : MVAlgebra.IsMVChain A)
    (hrc : ∀ u v : A, MVAlgebra.mvMul u u = MVAlgebra.mvZero →
      MVAlgebra.mvMul v v = MVAlgebra.mvZero → u = MVAlgebra.mvZero ∨ v = MVAlgebra.mvZero ∨
        ∃ m n : ℕ, MVAlgebra.mvNSMul (m + 1) u = MVAlgebra.mvNSMul (n + 1) v) :
    ∃ H : AddSubgroup ℚ,
      let _ : IsOrderedAddMonoid H := isOrderedAddMonoidRatSubgroup H
      Nonempty (MVEquiv A (MVAlgebra.Delta H)) := by
  have hperf : MVAlgebra.IsPerfect A := MVAlgebra.IsPerfect.of_isInVC_of_isMVChain hVC hchain
  let G := MVAlgebra.deltaInvCarrier A hperf
  let eA : MVEquiv (MVAlgebra.Delta G) A := hperf.deltaEquiv
  have hchainG : MVAlgebra.IsMVChain (MVAlgebra.Delta G) := ⟨MVAlgebra.Delta.isPerfect.nontrivial,
    fun x y ↦ (hchain.2 (eA x) (eA y)).elim
      (fun h ↦ Or.inl (by simpa using eA.symm.toMVHom.map_mvLe h))
      (fun h ↦ Or.inr (by simpa using eA.symm.toMVHom.map_mvLe h))⟩
  have htotalG : ∀ g₁ g₂ : G, g₁ ≤ g₂ ∨ g₂ ≤ g₁ := fun g₁ g₂ ↦ by
    let g : G := g₁ - g₂
    rcases hchainG.2 (MVAlgebra.Delta.ofZero (le_sup_right : (0 : G) ≤ g ⊔ 0))
        (MVAlgebra.Delta.ofZero (le_sup_right : (0 : G) ≤ (-g) ⊔ 0)) with hle | hle
    · left; rw [MVAlgebra.Delta.mvLe_iff_le, MVAlgebra.Delta.ofZero_le_ofZero_iff] at hle
      have hs := sub_le_sub_right hle ((-g) ⊔ 0)
      rw [sub_self, ← add_neg_sup_zero g, add_sub_cancel_right] at hs; exact sub_nonpos.mp hs
    · right; rw [MVAlgebra.Delta.mvLe_iff_le, MVAlgebra.Delta.ofZero_le_ofZero_iff] at hle
      have hs := sub_le_sub_right hle ((-g) ⊔ 0)
      rw [sub_self, ← add_neg_sup_zero g, add_sub_cancel_right] at hs; exact sub_nonneg.mp hs
  have hrad (g : G) (hg : 0 ≤ g) :
      MVAlgebra.mvMul (eA (MVAlgebra.Delta.ofZero hg)) (eA (MVAlgebra.Delta.ofZero hg)) =
        MVAlgebra.mvZero := by
    rw [← eA.map_mvMul, MVAlgebra.Delta.isPerfect.isInVC.mem_radical_iff_mvMul_self_eq_zero.mp
      (MVAlgebra.Delta.mem_radical_iff.mpr rfl), eA.map_mvZero]
  have hne (g : G) (hg : 0 ≤ g) (hg0 : g ≠ 0) :
      eA (MVAlgebra.Delta.ofZero hg) ≠ MVAlgebra.mvZero := fun h ↦ hg0 <| by
    have h' := congrArg eA.symm h
    rwa [eA.symm_apply_apply, eA.symm.map_mvZero, ← MVAlgebra.Delta.ofZero_zero,
      MVAlgebra.Delta.ofZero_inj] at h'
  have hcommG : ∀ x y : G, x ≠ 0 → ∃ (m : ℕ) (n : ℤ), 0 < m ∧ m • y = n • x := by
    intro x y hx
    by_cases hy : y = 0
    · subst hy; exact ⟨1, 0, Nat.one_pos, by simp⟩
    · have hsign (a : G) (ha : a ≠ 0) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ 0 ≤ s • a ∧ s • a ≠ 0 :=
        (htotalG 0 a).elim (fun h ↦ ⟨1, Or.inl rfl, by simpa using h, by simpa using ha⟩)
          (fun h ↦ ⟨-1, Or.inr rfl, by simpa using neg_nonneg.mpr h, by simpa using ha⟩)
      obtain ⟨sx, _, hx', hgx0⟩ := hsign x hx
      obtain ⟨sy, hsy, hy', hgy0⟩ := hsign y hy
      rcases hrc _ _ (hrad _ hx') (hrad _ hy') with h0 | h1 | ⟨m, n, hmn⟩
      · exact absurd h0 (hne _ hx' hgx0)
      · exact absurd h1 (hne _ hy' hgy0)
      · have hmn' : MVAlgebra.mvNSMul (m + 1) (MVAlgebra.Delta.ofZero hx') =
            MVAlgebra.mvNSMul (n + 1) (MVAlgebra.Delta.ofZero hy') := by
          have hm1 := eA.symm.toMVHom.map_mvNSMul (m + 1) (eA (MVAlgebra.Delta.ofZero hx'))
          have hm2 := eA.symm.toMVHom.map_mvNSMul (n + 1) (eA (MVAlgebra.Delta.ofZero hy'))
          have heq : eA.symm.toMVHom (MVAlgebra.mvNSMul (m + 1) _) =
              eA.symm.toMVHom (MVAlgebra.mvNSMul (n + 1) _) := congrArg eA.symm hmn
          rw [hm1, hm2] at heq; simpa using heq
        rw [MVAlgebra.Delta.mvNSMul_ofZero, MVAlgebra.Delta.mvNSMul_ofZero,
          MVAlgebra.Delta.ofZero_inj] at hmn'
        have hsy2 : sy * sy = 1 := by rcases hsy with rfl | rfl <;> norm_num
        refine ⟨n + 1, sy * ((m + 1 : ℤ) * sx), Nat.succ_pos n, ?_⟩
        have hz : sy • ((n + 1 : ℤ) • (sy • y)) = sy • ((m + 1 : ℤ) • (sx • x)) :=
          congrArg (sy • ·) (by simpa [← natCast_zsmul] using hmn'.symm)
        rw [← mul_zsmul, mul_comm sy (n + 1 : ℤ), mul_zsmul, ← mul_zsmul, ← mul_zsmul,
          mul_assoc (n + 1 : ℤ) sy sy, hsy2, mul_one,
          ← Nat.cast_succ (R := ℤ) n, natCast_zsmul] at hz
        simpa [mul_zsmul] using hz
  obtain ⟨H, ⟨eGH⟩⟩ := exists_addSubgroupRat_orderIso htotalG hcommG
  let _ : IsOrderedAddMonoid H := isOrderedAddMonoidRatSubgroup H
  exact ⟨H, ⟨eA.symm.trans (mvEquivDeltaOfOrderAddMonoidIso eGH)⟩⟩

/-- A structure `A` in `mvLanguage` models `perfQGeomTheory` if and only if `A` belongs to
`Perf^ℚ` (`isInPerfQ A`, including `Bool ≃_MV Delta ⊥`). -/
theorem realize_perfQGeomTheory_iff (A : Type w) [S : mvLanguage.Structure A] :
    perfQGeomTheory.Realize A ↔ isInPerfQ A := by
  classical
  constructor
  · intro hA
    let addA : A → A → A := fun x y ↦ S.funMap mvAddFunc ![x, y]
    let negA : A → A := fun x ↦ S.funMap mvNegFunc ![x]
    let zeroA : A := S.funMap mvZeroFunc ![]
    have hS : mvStructureRaw A addA negA zeroA = S := @mvStructureRaw_ofStructure A S
    have hA' : @GeometricTheory.Realize mvLanguage ℕ perfQGeomTheory A
        (mvStructureRaw A addA negA zeroA) := hS.symm ▸ hA
    have hmem : ∀ s ∈ ({mvAssocSequent, mvCommSequent, mvAddZeroSequent, mvNegNegSequent,
        mvAddNegZeroSequent, mvLukasiewiczSequent, mvVCSequent, mvNontrivialSequent,
        mvChainSequent, mvRadicalCommSequent} : Set _),
        @GeometricSequent.Realize mvLanguage ℕ s A (mvStructureRaw A addA negA zeroA) :=
      fun s hs ↦ hA' s (Set.mem_union_left _ (Set.mem_union_left _ hs))
    let instMV : MVAlgebra A :=
      ⟨addA, negA, zeroA,
       fun x y z ↦ hmem mvAssocSequent (by simp) ![x, y, z] trivial,
       fun x y ↦ hmem mvCommSequent (by simp) ![x, y] trivial,
       fun x ↦ hmem mvAddZeroSequent (by simp) ![x] trivial,
       fun x ↦ hmem mvNegNegSequent (by simp) ![x] trivial,
       fun x ↦ hmem mvAddNegZeroSequent (by simp) ![x] trivial,
       fun x y ↦ hmem mvLukasiewiczSequent (by simp) ![x, y] trivial⟩
    let _ : mvLanguage.Structure A := mvStructure A
    have hVC : MVAlgebra.IsInVC A := fun x ↦ by
      simpa using hmem mvVCSequent (by simp) ![x] trivial
    have hnt : Nontrivial A := MVAlgebra.nontrivial_iff_mvOne_ne_mvZero.mpr fun h10 ↦ by
      have h := hmem mvNontrivialSequent (by simp) ![]
      simp only [GeometricFormula.realize_equal, mvTerm.realize_zero, mvTerm.realize_one,
        GeometricFormula.realize_bot] at h
      exact h h10.symm
    have hchain : MVAlgebra.IsMVChain A := ⟨hnt, fun x y ↦ by
      have h := hmem mvChainSequent (by simp) ![x, y] trivial
      rwa [realize_gOr, GeometricFormula.realize_equal, GeometricFormula.realize_equal,
        mvTerm.realize_sub, mvTerm.realize_sub, mvTerm.realize_zero, Term.realize_var,
        Term.realize_var, Sum.elim_inr, Sum.elim_inr, ← MVAlgebra.mvLe_iff_mvSub_eq_zero,
        ← MVAlgebra.mvLe_iff_mvSub_eq_zero] at h⟩
    have hrc : ∀ u v : A, MVAlgebra.mvMul u u = MVAlgebra.mvZero →
        MVAlgebra.mvMul v v = MVAlgebra.mvZero → u = MVAlgebra.mvZero ∨ v = MVAlgebra.mvZero ∨
          ∃ m n : ℕ, MVAlgebra.mvNSMul (m + 1) u = MVAlgebra.mvNSMul (n + 1) v := by
      intro u v hu hv
      have h := hmem mvRadicalCommSequent (by simp) ![u, v] ⟨hu, hv⟩
      simp only [realize_gOr, GeometricFormula.realize_equal, Term.realize_var, Sum.elim_inr,
        mvTerm.realize_zero, GeometricFormula.realize_iSupAlong encodeNatNat_inj,
        mvTerm.realize_nsmul] at h
      rcases h with h | h | ⟨⟨m, n⟩, hmn⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨m, n, hmn⟩)
    obtain ⟨H, ⟨eDelta⟩⟩ := isInPerfQ_of_mvModel A hVC hchain hrc
    let _ : IsOrderedAddMonoid H := isOrderedAddMonoidRatSubgroup H
    exact ⟨H, ⟨hS ▸ @structureEquivOfMVEquiv A (MVAlgebra.Delta H) instMV _ eDelta⟩⟩
  · rintro ⟨H, ⟨e⟩⟩
    let _ : IsOrderedAddMonoid H := isOrderedAddMonoidRatSubgroup H
    let _ : mvLanguage.Structure (MVAlgebra.Delta H) := mvStructure (MVAlgebra.Delta H)
    exact (perfQGeomTheory.realize_equiv e).2 (delta_realize_perfQGeomTheory H)

/-- **Theorem 4.3 (`arXiv:2409.08682v1`, `main.tex:513-530`, sharp positive version)**: The class
`isInPerfQ` (`Perf^ℚ`, including `Bool ≃_MV Delta ⊥`) is geometrically axiomatizable in
`mvLanguage`. -/
theorem isGeometricAxiomatizable_perfQ :
    mvLanguage.IsGeometricAxiomatizable ℕ isInPerfQ.{w} :=
  ⟨perfQGeomTheory, fun A _ ↦ (realize_perfQGeomTheory_iff A).symm⟩

/-- Positive witness: `Bool` (with `MVAlgebra.ofBooleanAlgebra Bool`) belongs to `isInPerfQ`. -/
theorem isInPerfQ_bool :
    @isInPerfQ Bool (@mvStructure Bool (MVAlgebra.ofBooleanAlgebra Bool)) := by
  let _ : MVAlgebra Bool := MVAlgebra.ofBooleanAlgebra Bool
  let _ : IsOrderedAddMonoid (⊥ : AddSubgroup ℚ) := isOrderedAddMonoidRatSubgroup ⊥
  let ePUnit : (⊥ : AddSubgroup ℚ) ≃+o PUnit.{1} :=
    { toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ 0
      left_inv := fun h ↦ Subtype.ext (AddSubgroup.mem_bot.mp h.2).symm, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_le_map_iff' := fun {a b} ↦ by
        have ha : a = 0 := Subtype.ext (AddSubgroup.mem_bot.mp a.2)
        have hb : b = 0 := Subtype.ext (AddSubgroup.mem_bot.mp b.2)
        rw [ha, hb]; simp }
  exact ⟨⊥, ⟨@structureEquivOfMVEquiv Bool (MVAlgebra.Delta (⊥ : AddSubgroup ℚ))
    (MVAlgebra.ofBooleanAlgebra Bool) _
    ((MVAlgebra.Delta.punitEquivBool.symm).trans (mvEquivDeltaOfOrderAddMonoidIso ePUnit.symm))⟩⟩

/-- Positive witness: `MVAlgebra.ChangChain` belongs to `isInPerfQPos`. -/
theorem isInPerfQPos_changChain :
    @isInPerfQPos MVAlgebra.ChangChain (mvStructure MVAlgebra.ChangChain) := by
  let _ : IsOrderedAddMonoid (Int.castAddHom ℚ).range := isOrderedAddMonoidRatSubgroup _
  exact ⟨(Int.castAddHom ℚ).range,
    ⟨⟨⟨(1 : ℚ), 1, rfl⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩,
    ⟨structureEquivOfMVEquiv (MVAlgebra.Delta.changChainEquiv.symm.trans
      (mvEquivDeltaOfOrderAddMonoidIso intOrderIsoRatRange))⟩⟩

/-- Positive witness: `MVAlgebra.Delta ℚ` belongs to `isInPerfQPos`. -/
theorem isInPerfQPos_deltaRat :
    @isInPerfQPos (MVAlgebra.Delta ℚ) (mvStructure (MVAlgebra.Delta ℚ)) := by
  let _ : IsOrderedAddMonoid (⊤ : AddSubgroup ℚ) := isOrderedAddMonoidRatSubgroup ⊤
  exact ⟨⊤, ⟨⟨⟨1, trivial⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩,
    ⟨structureEquivOfMVEquiv (mvEquivDeltaOfOrderAddMonoidIso ratOrderIsoRatTop)⟩⟩

end PerfQ

/-! ### Section 5: Directed-Colimit Obstruction for $Perf^{\mathbb{Q}}_{>0}$ -/

section ColimitObstruction

private def boolToChang : @MVHom Bool MVAlgebra.ChangChain (MVAlgebra.ofBooleanAlgebra Bool) _ :=
  let _ : MVAlgebra Bool := MVAlgebra.ofBooleanAlgebra Bool
  { toFun := fun b ↦ if b then MVAlgebra.mvOne else MVAlgebra.mvZero
    map_mvZero' := rfl, map_mvNeg' := fun b ↦ by cases b <;> rfl
    map_mvAdd' := fun a b ↦ by cases a <;> cases b <;> simp [MVAlgebra.ofBooleanAlgebra_mvAdd] }

private lemma toBoolHom_boolToChang (b : Bool) :
    MVAlgebra.ChangChain.toBoolHom (boolToChang b) = b := by
  let _ : MVAlgebra Bool := MVAlgebra.ofBooleanAlgebra Bool
  cases b
  · exact MVAlgebra.ChangChain.toBoolHom.map_mvZero
  · exact MVAlgebra.ChangChain.toBoolHom.map_mvOne

private noncomputable def idemChang : MVHom MVAlgebra.ChangChain MVAlgebra.ChangChain :=
  let _ : MVAlgebra Bool := MVAlgebra.ofBooleanAlgebra Bool
  boolToChang.comp MVAlgebra.ChangChain.toBoolHom

private lemma idemChang_idem (x : MVAlgebra.ChangChain) :
    idemChang (idemChang x) = idemChang x := by
  change boolToChang (MVAlgebra.ChangChain.toBoolHom
    (boolToChang (MVAlgebra.ChangChain.toBoolHom x))) =
    boolToChang (MVAlgebra.ChangChain.toBoolHom x)
  rw [toBoolHom_boolToChang]

private structure ChangCollapseStage (_ : ℕ) : Type w where
  down : ULift.{w} MVAlgebra.ChangChain

private def mkStage (m : ℕ) (c : MVAlgebra.ChangChain) : ChangCollapseStage.{w} m := ⟨⟨c⟩⟩

@[instance_reducible]
private def instMVAlgebraChangCollapseStage (m : ℕ) : MVAlgebra (ChangCollapseStage.{w} m) where
  mvAdd x y := mkStage m (MVAlgebra.mvAdd x.down.down y.down.down)
  mvNeg x := mkStage m (MVAlgebra.mvNeg x.down.down)
  mvZero := mkStage m MVAlgebra.mvZero
  mvAdd_assoc x y z :=
    congrArg (mkStage m) (MVAlgebra.mvAdd_assoc x.down.down y.down.down z.down.down)
  mvAdd_comm x y := congrArg (mkStage m) (MVAlgebra.mvAdd_comm x.down.down y.down.down)
  mvAdd_zero x := congrArg (mkStage m) (MVAlgebra.mvAdd_zero x.down.down)
  mvNeg_neg x := congrArg (mkStage m) (MVAlgebra.mvNeg_neg x.down.down)
  mvAdd_neg_zero x := congrArg (mkStage m) (MVAlgebra.mvAdd_neg_zero x.down.down)
  lukasiewicz x y := congrArg (mkStage m) (MVAlgebra.lukasiewicz x.down.down y.down.down)

attribute [local instance] instMVAlgebraChangCollapseStage

@[instance_reducible]
private def instMVStructureChangCollapseStage (m : ℕ) :
    mvLanguage.Structure (ChangCollapseStage.{w} m) :=
  mvStructure (ChangCollapseStage.{w} m)

attribute [local instance] instMVStructureChangCollapseStage

private def changStageEquiv (m : ℕ) :
    MVEquiv (ChangCollapseStage.{w} m) MVAlgebra.ChangChain where
  toFun x := x.down.down; invFun := mkStage m; left_inv _ := rfl; right_inv _ := rfl
  map_mvZero' := rfl; map_mvNeg' _ := rfl; map_mvAdd' _ _ := rfl

private noncomputable def changCollapseMVHom (m n : ℕ) :
    MVHom (ChangCollapseStage.{w} m) (ChangCollapseStage.{w} n) :=
  if m = n then
    { toFun := fun x ↦ ⟨x.down⟩, map_mvZero' := rfl, map_mvNeg' := fun _ ↦ rfl,
      map_mvAdd' := fun _ _ ↦ rfl }
  else
    { toFun := fun x ↦ mkStage n (idemChang x.down.down)
      map_mvZero' := congrArg (mkStage n) idemChang.map_mvZero
      map_mvNeg' := fun x ↦ congrArg (mkStage n) (idemChang.map_mvNeg x.down.down)
      map_mvAdd' := fun x y ↦ congrArg (mkStage n) (idemChang.map_mvAdd x.down.down y.down.down) }

private noncomputable def changCollapseLangHom (m n : ℕ) (_ : m ≤ n) :
    ChangCollapseStage.{w} m →[mvLanguage] ChangCollapseStage.{w} n :=
  structureHomOfMVHom (changCollapseMVHom m n)

private lemma changCollapseMVHom_of_eq (m : ℕ) (x : ChangCollapseStage.{w} m) :
    changCollapseMVHom m m x = x := by
  simp only [changCollapseMVHom, ↓reduceIte]; rfl

private lemma changCollapseMVHom_of_ne {m n : ℕ} (hne : m ≠ n) (x : ChangCollapseStage.{w} m) :
    changCollapseMVHom m n x = mkStage n (idemChang x.down.down) := by
  simp only [changCollapseMVHom, hne, ↓reduceIte]; rfl

private instance instDirectedSystemChangCollapse :
    DirectedSystem ChangCollapseStage.{w} (fun m n h ↦ changCollapseLangHom m n h) where
  map_self m x := changCollapseMVHom_of_eq m x
  map_map {k j i} hij hjk x := by
    change changCollapseMVHom j k (changCollapseMVHom i j x) = changCollapseMVHom i k x
    by_cases h₁ : i = j
    · subst h₁; rw [changCollapseMVHom_of_eq]
    · by_cases h₂ : j = k
      · subst h₂; rw [changCollapseMVHom_of_eq]
      · have h₃ : i ≠ k := fun h ↦ h₁ (Nat.le_antisymm hij (h ▸ hjk))
        rw [changCollapseMVHom_of_ne h₁, changCollapseMVHom_of_ne h₂, changCollapseMVHom_of_ne h₃]
        exact congrArg (mkStage k) (idemChang_idem x.down.down)

attribute [local instance] instDirectedSystemChangCollapse

private lemma changCollapse_stage_isInPerfQPos (m : ℕ) :
    isInPerfQPos (ChangCollapseStage.{w} m) := by
  let _ : IsOrderedAddMonoid (Int.castAddHom ℚ).range := isOrderedAddMonoidRatSubgroup _
  exact ⟨(Int.castAddHom ℚ).range,
    ⟨⟨⟨(1 : ℚ), 1, rfl⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩,
    ⟨structureEquivOfMVEquiv ((changStageEquiv m).trans
      (MVAlgebra.Delta.changChainEquiv.symm.trans
        (mvEquivDeltaOfOrderAddMonoidIso intOrderIsoRatRange)))⟩⟩

private lemma toBoolHom_changCollapseMVHom {r m : ℕ} (x : ChangCollapseStage.{w} r) :
    MVAlgebra.ChangChain.toBoolHom (changCollapseMVHom r m x).down.down =
      MVAlgebra.ChangChain.toBoolHom x.down.down := by
  dsimp only [changCollapseMVHom]; split_ifs <;> [rfl; exact toBoolHom_boolToChang _]

private noncomputable def homDirectLimitChangCollapseEquivBool :
    @Language.Equiv mvLanguage (HomDirectLimit (changCollapseLangHom.{w})) Bool
      _ (@mvStructure Bool (MVAlgebra.ofBooleanAlgebra Bool)) := by
  let _ : MVAlgebra Bool := MVAlgebra.ofBooleanAlgebra Bool
  let _ : mvLanguage.Structure Bool := mvStructure Bool
  let f := changCollapseLangHom.{w}
  let toBool : HomDirectLimit f → Bool :=
    Quotient.lift (fun p : Σ m, ChangCollapseStage.{w} m ↦
      MVAlgebra.ChangChain.toBoolHom p.2.down.down) fun p q ⟨k, hpk, hqk, h⟩ ↦ by
      have hk := congrArg (fun z : ChangCollapseStage.{w} k ↦
        MVAlgebra.ChangChain.toBoolHom z.down.down) h
      simpa only [f, changCollapseLangHom, structureHomOfMVHom_apply,
        toBoolHom_changCollapseMVHom] using hk
  let liftBool : Bool →[mvLanguage] ChangCollapseStage.{w} 0 :=
    structureHomOfMVHom ((changStageEquiv 0).symm.toMVHom.comp boolToChang)
  let ofBoolHom : Bool →[mvLanguage] HomDirectLimit f := (HomDirectLimit.cocone f 0).comp liftBool
  have hright : ∀ z : HomDirectLimit f, ofBoolHom (toBool z) = z := by
    intro z; obtain ⟨m, x, rfl⟩ := HomDirectLimit.exists_cocone_eq f z
    change HomDirectLimit.cocone f 0
      ⟨⟨boolToChang (MVAlgebra.ChangChain.toBoolHom x.down.down)⟩⟩ =
      HomDirectLimit.cocone f m x
    rw [(HomDirectLimit.cocone_comp_map f (Nat.zero_le (m + 1)) _).symm,
      (HomDirectLimit.cocone_comp_map f (Nat.le_succ m) x).symm]
    congr 1
    change changCollapseMVHom 0 (m + 1)
      ⟨⟨boolToChang (MVAlgebra.ChangChain.toBoolHom x.down.down)⟩⟩ =
      changCollapseMVHom m (m + 1) x
    dsimp [changCollapseMVHom]
    split_ifs <;> try omega
    apply congrArg (mkStage (m + 1))
    change idemChang (boolToChang (MVAlgebra.ChangChain.toBoolHom x.down.down)) =
      idemChang x.down.down
    simp only [idemChang, MVHom.comp_apply, toBoolHom_boolToChang]
  exact Language.Equiv.symm
    { toFun := ofBoolHom, invFun := toBool
      left_inv := fun b ↦ toBoolHom_boolToChang b, right_inv := hright
      map_fun' := ofBoolHom.map_fun', map_rel' := fun r ↦ r.elim }

private lemma not_isInPerfQPos_bool :
    ¬ @isInPerfQPos Bool (@mvStructure Bool (MVAlgebra.ofBooleanAlgebra Bool)) := by
  let _ : MVAlgebra Bool := MVAlgebra.ofBooleanAlgebra Bool
  let _ : mvLanguage.Structure Bool := mvStructure Bool
  rintro ⟨H, ⟨h₀, h₁, hne⟩, ⟨e⟩⟩
  let _ : IsOrderedAddMonoid H := isOrderedAddMonoidRatSubgroup H
  let _ : mvLanguage.Structure (MVAlgebra.Delta H) := mvStructure (MVAlgebra.Delta H)
  obtain ⟨h, hh⟩ : ∃ h : H, (0 : H) < h := by
    rcases lt_trichotomy (0 : H) (h₀ - h₁) with hpos | heq | hneg
    · exact ⟨h₀ - h₁, hpos⟩
    · exact absurd heq.symm (sub_ne_zero.mpr hne)
    · exact ⟨-(h₀ - h₁), neg_pos.mpr hneg⟩
  let x₀ : MVAlgebra.Delta H := MVAlgebra.mvZero
  let x₁ : MVAlgebra.Delta H := MVAlgebra.Delta.ofZero hh.le
  let x₂ : MVAlgebra.Delta H := MVAlgebra.Delta.ofZero (add_pos hh hh).le
  have hb01 : e.symm x₀ ≠ e.symm x₁ := fun heq ↦ hh.ne'
    (congrArg (MVAlgebra.Delta.snd (G := H)) (e.symm.injective heq)).symm
  have hb02 : e.symm x₀ ≠ e.symm x₂ := fun heq ↦ (add_pos hh hh).ne'
    (congrArg (MVAlgebra.Delta.snd (G := H)) (e.symm.injective heq)).symm
  have hb12 : e.symm x₁ ≠ e.symm x₂ := fun heq ↦ by
    have hhh : (h : ℚ) = (h : ℚ) + (h : ℚ) :=
      congrArg (fun z : MVAlgebra.Delta H ↦ (z.snd : ℚ)) (e.symm.injective heq)
    linarith [show (0 : ℚ) < (h : ℚ) from hh]
  cases hb0 : e.symm x₀ <;> cases hb1 : e.symm x₁ <;> cases hb2 : e.symm x₂ <;> simp_all

/-- **Theorem 4.3 (`arXiv:2409.08682v1`, `main.tex:513-530`, colimit obstruction)**:
The nontrivial subclass `Perf^ℚ_{>0}` (`isInPerfQPos`, requiring `Nontrivial H`) is NOT closed
under directed colimits (`ChangChain` collapsing onto `Bool`), hence is NOT geometrically
axiomatizable over any branching carrier `ι`. -/
theorem not_isGeometricAxiomatizable_perfQPos (ι : Type uι) :
    ¬ mvLanguage.IsGeometricAxiomatizable ι isInPerfQPos.{w} := by
  refine IsGeometricAxiomatizable.not_of_not_homDirectLimit₀ (I := ℕ)
    (M := ChangCollapseStage.{w}) changCollapseLangHom changCollapse_stage_isInPerfQPos ?_
  rintro ⟨H, hnt, ⟨e⟩⟩
  let _ : MVAlgebra Bool := MVAlgebra.ofBooleanAlgebra Bool
  let _ : mvLanguage.Structure Bool := mvStructure Bool
  let _ : IsOrderedAddMonoid H := isOrderedAddMonoidRatSubgroup H
  let _ : mvLanguage.Structure (MVAlgebra.Delta H) := mvStructure (MVAlgebra.Delta H)
  exact not_isInPerfQPos_bool ⟨H, hnt, ⟨e.comp homDirectLimitChangCollapseEquivBool.symm⟩⟩

end ColimitObstruction

end Papers.arxiv_2409_08682
