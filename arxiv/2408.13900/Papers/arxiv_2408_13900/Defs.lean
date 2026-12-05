module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leo Gitin, "Undecidability of expansions of
   Laurent series fields by cyclic discrete subgroups", arXiv:2408.13900 (v1),
   https://arxiv.org/abs/2408.13900v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import Mathlib.FieldTheory.Perfect
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.RingTheory.LaurentSeries
import TauCeti.RingTheory.LaurentSeries.PowerSubSelf

/-!
# Core Definitions, Frobenius, Artin–Schreier, and the `p`-Omitting Valuation

This module formalizes the foundational algebraic and model-theoretic definitions for
Leo Gitin, *Undecidability of expansions of Laurent series fields by cyclic discrete subgroups*
(`arXiv:2408.13900v1`), on canonical `LaurentSeries F` (`HahnSeries ℤ F`) carriers under standard
Lean axioms.

## Source correspondence

- Introduction (`main.tex`, lines 77–108): canonical indeterminate `laurentT`, cyclic subgroup
  set `zpowersSet`, positive/nonnegative power sets `posPowersSet` and `nonnegPowersSet`, and the
  first-order ring expansion language `ringConstPredLang` with canonical structure
  `ringConstPredStructure` for `(R, α, S)`.
- Remark 1 (`main.tex`, lines 111–117): additive Artin–Schreier map `artinSchreierMap`,
  `p`-th power coefficient formulas `coeff_pow_char` and `coeff_pow_char_of_not_dvd` on
  `LaurentSeries R`, Frobenius properties `frobenius_bijective_of_finite`,
  `frobenius_laurentSeries_injective`, `not_surjective_frobenius_laurentSeries`,
  `mem_range_frobenius_laurentSeries_iff`, and negative-order Artin–Schreier valuation
  `artinSchreier_order_of_neg`.
- Definition 5 and Footnote 1 (`main.tex`, lines 168–180): `p`-th-powers-omitting `t`-adic
  valuation `pOmitVal` (via `pOmitSupport`), ultrametric/Artin–Schreier properties, exponent
  divisibility decomposition `pMulPart` and `pNonMulPart`, and non-valuation witnesses
  `pOmitVal_one` and `pOmitVal_not_additive_mul`.
-/

public section

namespace Papers.arxiv_2408_13900

open FirstOrder FirstOrder.Language

/-! ### 1. Indeterminate, Cyclic Subgroup / Power Sets, and Expansion Language -/

/-- The canonical indeterminate `t` in the Laurent series ring `LaurentSeries R`, realized as
`HahnSeries.single 1 1`. -/
noncomputable def laurentT (R : Type*) [Semiring R] : LaurentSeries R :=
  HahnSeries.single 1 1

/-- Definitional unfolding of `laurentT`. -/
theorem laurentT_def (R : Type*) [Semiring R] : laurentT R = HahnSeries.single 1 1 := by rfl

/-- Coefficient formula for the indeterminate `laurentT R`. -/
@[simp, grind =]
theorem coeff_laurentT (R : Type*) [Semiring R] (n : ℤ) :
    (laurentT R).coeff n = if n = 1 then 1 else 0 := by
  by_cases hn : n = 1 <;> simp [laurentT, hn]

/-- Over a nontrivial semiring, the indeterminate `laurentT R` is nonzero. -/
@[simp]
theorem laurentT_ne_zero (R : Type*) [Semiring R] [Nontrivial R] : laurentT R ≠ 0 := by
  simp [laurentT]

/-- The `t`-adic order of the indeterminate `laurentT R` is `1`. -/
@[simp, grind =]
theorem order_laurentT (R : Type*) [Semiring R] [Nontrivial R] : (laurentT R).order = 1 := by
  simp [laurentT]

/-- The `WithTop ℤ`-valued order of the indeterminate `laurentT R` is `1`. -/
@[simp, grind =]
theorem orderTop_laurentT (R : Type*) [Semiring R] [Nontrivial R] : (laurentT R).orderTop = 1 := by
  simp [laurentT]

/-- Natural powers of `laurentT R` are monic monomials `HahnSeries.single n 1`. -/
@[simp, grind =]
theorem laurentT_pow (R : Type*) [Semiring R] (n : ℕ) :
    laurentT R ^ n = HahnSeries.single (n : ℤ) 1 :=
  (RatFunc.single_one_eq_pow n).symm

/-- Integer powers of `laurentT F` over a field `F` are monic monomials `HahnSeries.single z 1`. -/
@[simp, grind =]
theorem laurentT_zpow (F : Type*) [Field F] (z : ℤ) :
    laurentT F ^ z = HahnSeries.single z 1 :=
  (RatFunc.single_zpow z).symm

/-- `t`-adic order of `laurentT R ^ n` over a nontrivial semiring. -/
theorem order_laurentT_pow (R : Type*) [Semiring R] [Nontrivial R] (n : ℕ) :
    (laurentT R ^ n).order = (n : ℤ) := by
  simp

/-- `t`-adic order of `laurentT F ^ z` over a field. -/
theorem order_laurentT_zpow (F : Type*) [Field F] (z : ℤ) :
    (laurentT F ^ z).order = z := by
  simp

/-- The set `{α ^ z | z : ℤ}` of all integer powers of `α` in a `DivInvMonoid`. -/
def zpowersSet {G : Type*} [DivInvMonoid G] (α : G) : Set G :=
  {x : G | ∃ z : ℤ, x = α ^ z}

/-- Definitional unfolding of `zpowersSet`. -/
theorem zpowersSet_def {G : Type*} [DivInvMonoid G] (α : G) :
    zpowersSet α = {x : G | ∃ z : ℤ, x = α ^ z} := by rfl

/-- Membership characterization for `zpowersSet`. -/
@[simp, grind =]
theorem mem_zpowersSet_iff {G : Type*} [DivInvMonoid G] {α x : G} :
    x ∈ zpowersSet α ↔ ∃ z : ℤ, x = α ^ z := by rfl

/-- In a `GroupWithZero`, for `α ≠ 0`, `zpowersSet α` coincides with the underlying-element image
of the cyclic subgroup `Subgroup.zpowers (Units.mk0 α hα)` of `Gˣ`. -/
theorem mem_zpowersSet_iff_mem_zpowers_units {G : Type*} [GroupWithZero G] {α : G} (hα : α ≠ 0)
    {x : G} :
    x ∈ zpowersSet α ↔ ∃ u ∈ Subgroup.zpowers (Units.mk0 α hα), (u : G) = x := by
  simp only [mem_zpowersSet_iff, Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨z, hx⟩ ↦ ⟨Units.mk0 α hα ^ z, ⟨z, rfl⟩, by simp [hx]⟩,
    fun ⟨_, ⟨z, hu⟩, hx⟩ ↦ ⟨z, by simp [← hx, ← hu]⟩⟩

/-- Set equality identifying `zpowersSet α` (`α ≠ 0`) with the coercion image of
`Subgroup.zpowers (Units.mk0 α hα)`. -/
theorem zpowersSet_eq_image_zpowers_units {G : Type*} [GroupWithZero G] {α : G} (hα : α ≠ 0) :
    zpowersSet α = ((↑) : Gˣ → G) '' (Subgroup.zpowers (Units.mk0 α hα) : Set Gˣ) := by
  ext x
  exact mem_zpowersSet_iff_mem_zpowers_units hα

/-- The set `{α ^ n | n > 0}` of strictly positive natural powers of `α`. -/
def posPowersSet {M : Type*} [Monoid M] (α : M) : Set M :=
  {x : M | ∃ n : ℕ, 0 < n ∧ x = α ^ n}

/-- Definitional unfolding of `posPowersSet`. -/
theorem posPowersSet_def {M : Type*} [Monoid M] (α : M) :
    posPowersSet α = {x : M | ∃ n : ℕ, 0 < n ∧ x = α ^ n} := by rfl

/-- Membership characterization for `posPowersSet`. -/
@[simp, grind =]
theorem mem_posPowersSet_iff {M : Type*} [Monoid M] {α x : M} :
    x ∈ posPowersSet α ↔ ∃ n : ℕ, 0 < n ∧ x = α ^ n := by rfl

/-- The set `{α ^ n | n : ℕ}` of all nonnegative natural powers of `α`. -/
def nonnegPowersSet {M : Type*} [Monoid M] (α : M) : Set M :=
  {x : M | ∃ n : ℕ, x = α ^ n}

/-- Definitional unfolding of `nonnegPowersSet`. -/
theorem nonnegPowersSet_def {M : Type*} [Monoid M] (α : M) :
    nonnegPowersSet α = {x : M | ∃ n : ℕ, x = α ^ n} := by rfl

/-- Membership characterization for `nonnegPowersSet`. -/
@[simp, grind =]
theorem mem_nonnegPowersSet_iff {M : Type*} [Monoid M] {α x : M} :
    x ∈ nonnegPowersSet α ↔ ∃ n : ℕ, x = α ^ n := by rfl

/-- Decomposition `nonnegPowersSet α = insert 1 (posPowersSet α)`. -/
theorem nonnegPowersSet_eq_insert_posPowersSet {M : Type*} [Monoid M] (α : M) :
    nonnegPowersSet α = insert 1 (posPowersSet α) := by
  ext x
  simp only [mem_nonnegPowersSet_iff, Set.mem_insert_iff, mem_posPowersSet_iff]
  constructor
  · rintro ⟨_ | n, rfl⟩
    · exact Or.inl (pow_zero α)
    · exact Or.inr ⟨n + 1, Nat.succ_pos n, rfl⟩
  · rintro (rfl | ⟨n, _, rfl⟩)
    · exact ⟨0, (pow_zero α).symm⟩
    · exact ⟨n, rfl⟩

/-- Arity-indexed function symbols adding a single distinguished constant symbol. -/
inductive ConstPredFunc : ℕ → Type
  /-- The nullary constant symbol naming the distinguished element `α`. -/
  | const : ConstPredFunc 0
  deriving DecidableEq

/-- Arity-indexed relation symbols adding a single unary predicate symbol. -/
inductive ConstPredRel : ℕ → Type
  /-- The unary relation symbol naming membership in the distinguished subset `S`. -/
  | pred : ConstPredRel 1
  deriving DecidableEq

/-- The auxiliary language consisting solely of one constant symbol and one unary relation. -/
@[expose]
def constPredOnlyLang : FirstOrder.Language.{0, 0} :=
  { Functions := ConstPredFunc, Relations := ConstPredRel }

/-- Definitional unfolding of `constPredOnlyLang`. -/
theorem constPredOnlyLang_def :
    constPredOnlyLang = { Functions := ConstPredFunc, Relations := ConstPredRel } := rfl

/-- `constPredOnlyLang` is a computable first-order language. -/
instance instComputableLanguageConstPredOnlyLang :
    ComputableLanguage constPredOnlyLang where
  encodeFunc f := match f with | .const => 0
  encodeFunc_injective := fun {_} f₁ f₂ _ ↦ by cases f₁; cases f₂; rfl
  encodeRel r := match r with | .pred => 0
  encodeRel_injective := fun {_} r₁ r₂ _ ↦ by cases r₁; cases r₂; rfl
  computablePred_funcRange := by
    have hp : ComputablePred fun p : ℕ × ℕ ↦ p = (0, 0) :=
      Computable.computablePred (((Primrec.eq (α := ℕ × ℕ)).decide.comp Primrec.id
        (Primrec.const (0, 0))).to_comp.of_eq fun _ ↦ by simp)
    refine hp.of_eq fun ⟨n, c⟩ ↦ ⟨fun h ↦ by cases h; exact ⟨.const, rfl⟩,
      fun ⟨f, hf⟩ ↦ by cases f; cases hf; rfl⟩
  computablePred_relRange := by
    have hp : ComputablePred fun p : ℕ × ℕ ↦ p = (1, 0) :=
      Computable.computablePred (((Primrec.eq (α := ℕ × ℕ)).decide.comp Primrec.id
        (Primrec.const (1, 0))).to_comp.of_eq fun _ ↦ by simp)
    refine hp.of_eq fun ⟨n, c⟩ ↦ ⟨fun h ↦ by cases h; exact ⟨.pred, rfl⟩,
      fun ⟨r, hr⟩ ↦ by cases r; cases hr; rfl⟩

/-- The first-order language of rings expanded by one distinguished constant symbol and one unary
predicate symbol, defined as `Language.ring.sum constPredOnlyLang`. -/
@[expose]
def ringConstPredLang : FirstOrder.Language.{0, 0} :=
  FirstOrder.Language.ring.sum constPredOnlyLang

/-- Definitional unfolding of `ringConstPredLang`. -/
theorem ringConstPredLang_def :
    ringConstPredLang = FirstOrder.Language.ring.sum constPredOnlyLang := rfl

/-- `ringConstPredLang` is a computable first-order language. -/
instance instComputableLanguageRingConstPredLang :
    ComputableLanguage ringConstPredLang :=
  instComputableLanguageSum FirstOrder.Language.ring constPredOnlyLang

/-- Canonical `ringConstPredLang`-structure on a ring `R` interpreting the ring operations
standardly, the distinguished constant symbol as `α`, and the unary predicate symbol as `S`. -/
@[instance_reducible]
def ringConstPredStructure (R : Type*) [Ring R] (α : R) (S : Set R) :
    ringConstPredLang.Structure R where
  funMap {n} f v :=
    match f with
    | Sum.inl rf =>
      @Structure.funMap FirstOrder.Language.ring R
        (FirstOrder.Ring.compatibleRingOfRing R).toStructure n rf v
    | Sum.inr ConstPredFunc.const => α
  RelMap {n} r v :=
    match r with
    | Sum.inl rr => rr.elim
    | Sum.inr ConstPredRel.pred => v 0 ∈ S

/-- Ring function symbols in `ringConstPredStructure R α S` evaluate via the canonical ring
structure on `R`. -/
@[simp]
theorem ringConstPredStructure_funMap_inl (R : Type*) [Ring R] (α : R) (S : Set R) {n : ℕ}
    (f : FirstOrder.Language.ring.Functions n) (v : Fin n → R) :
    @Structure.funMap ringConstPredLang R (ringConstPredStructure R α S) n (Sum.inl f) v =
      @Structure.funMap FirstOrder.Language.ring R
        (FirstOrder.Ring.compatibleRingOfRing R).toStructure n f v := by rfl

/-- The distinguished constant symbol in `ringConstPredStructure R α S` evaluates to `α`. -/
@[simp]
theorem ringConstPredStructure_funMap_const (R : Type*) [Ring R] (α : R) (S : Set R)
    (v : Fin 0 → R) :
    @Structure.funMap ringConstPredLang R (ringConstPredStructure R α S) 0
      (Sum.inr ConstPredFunc.const) v = α := by rfl

/-- Vacuous evaluation of `Language.ring` relation symbols in `ringConstPredStructure R α S`. -/
@[simp]
theorem ringConstPredStructure_relMap_inl (R : Type*) [Ring R] (α : R) (S : Set R) {n : ℕ}
    (r : FirstOrder.Language.ring.Relations n) (v : Fin n → R) :
    @Structure.RelMap ringConstPredLang R (ringConstPredStructure R α S) n (Sum.inl r) v =
      False := r.elim

/-- The unary predicate symbol in `ringConstPredStructure R α S` evaluates to membership in `S`. -/
@[simp]
theorem ringConstPredStructure_relMap_pred (R : Type*) [Ring R] (α : R) (S : Set R)
    (v : Fin 1 → R) :
    @Structure.RelMap ringConstPredLang R (ringConstPredStructure R α S) 1
      (Sum.inr ConstPredRel.pred) v ↔ v 0 ∈ S := by rfl

/-- Canonical language inclusion `Language.ring →ᴸ ringConstPredLang`. -/
def ringToConstPredLHom : FirstOrder.Language.ring →ᴸ ringConstPredLang :=
  LHom.sumInl

/-- Definitional unfolding of `ringToConstPredLHom`. -/
theorem ringToConstPredLHom_def :
    ringToConstPredLHom = (LHom.sumInl : FirstOrder.Language.ring →ᴸ ringConstPredLang) := by rfl

/-- Action of `ringToConstPredLHom` on function symbols. -/
@[simp, grind =]
theorem ringToConstPredLHom_onFunction {n : ℕ} (f : FirstOrder.Language.ring.Functions n) :
    ringToConstPredLHom.onFunction f = Sum.inl f := by rfl

/-- Action of `ringToConstPredLHom` on relation symbols. -/
@[simp, grind =]
theorem ringToConstPredLHom_onRelation {n : ℕ} (r : FirstOrder.Language.ring.Relations n) :
    ringToConstPredLHom.onRelation r = Sum.inl r := by rfl

/-- `ringToConstPredLHom` is symbol-injective. -/
theorem ringToConstPredLHom_injective : ringToConstPredLHom.Injective :=
  LHom.sumInl_injective

/-- Reduct of `ringConstPredStructure R α S` along `ringToConstPredLHom` recovers the standard
`Language.ring`-structure on `R`. -/
@[simp]
theorem ringToConstPredLHom_reduct (R : Type*) [Ring R] (α : R) (S : Set R) :
    @LHom.reduct FirstOrder.Language.ring ringConstPredLang ringToConstPredLHom R
      (ringConstPredStructure R α S) =
      (FirstOrder.Ring.compatibleRingOfRing R).toStructure :=
  congrArg₂ (@Structure.mk _ R) rfl (funext fun _ ↦ funext fun r ↦ r.elim)

/-- `ringConstPredStructure R α S` is an expansion of the standard `Language.ring`-structure on `R`
along `ringToConstPredLHom`. -/
theorem ringToConstPredLHom_isExpansionOn (R : Type*) [Ring R] (α : R) (S : Set R) :
    @LHom.IsExpansionOn FirstOrder.Language.ring ringConstPredLang ringToConstPredLHom R
      (FirstOrder.Ring.compatibleRingOfRing R).toStructure (ringConstPredStructure R α S) := by
  let _ : FirstOrder.Language.ring.Structure R :=
    (FirstOrder.Ring.compatibleRingOfRing R).toStructure
  let _ : ringConstPredLang.Structure R := ringConstPredStructure R α S
  exact ⟨fun _ _ ↦ rfl, fun r _ ↦ r.elim⟩

/-! ### 2. Frobenius and Artin–Schreier on `LaurentSeries` -/

/-- `LaurentSeries R` inherits characteristic `p` from `R` via `HahnSeries.C`. -/
scoped instance instCharPLaurentSeries (p : ℕ) (R : Type*) [Semiring R] [CharP R p] :
    CharP (LaurentSeries R) p :=
  charP_of_injective_ringHom (f := HahnSeries.C)
    (fun _ _ h ↦ by simpa using congrArg (fun z : LaurentSeries R ↦ z.coeff 0) h) p

/-- The additive Artin–Schreier homomorphism `x ↦ x ^ p - x` on a commutative ring of prime
characteristic `p`. -/
def artinSchreierMap (p : ℕ) (R : Type*) [CommRing R] [CharP R p] [Fact p.Prime] : R →+ R where
  toFun x := x ^ p - x
  map_zero' := by simp [(Fact.out : p.Prime).ne_zero]
  map_add' x y := by rw [add_pow_char]; ring

/-- Unapplied function unfolding of `artinSchreierMap`. -/
theorem artinSchreierMap_def (p : ℕ) (R : Type*) [CommRing R] [CharP R p] [Fact p.Prime] :
    ⇑(artinSchreierMap p R) = fun x : R ↦ x ^ p - x := by rfl

/-- Pointwise evaluation of `artinSchreierMap`. -/
@[simp, grind =]
theorem artinSchreierMap_apply {p : ℕ} {R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (x : R) :
    artinSchreierMap p R x = x ^ p - x := by rfl

private lemma coeff_pow_char_trunc_sum {p : ℕ} {R : Type*} [CommRing R] [CharP R p]
    [Fact p.Prime] (x : LaurentSeries R) (k : ℤ) :
    (x ^ p).coeff k =
      ∑ n ∈ Finset.Ico x.order (max 1 (|k| + 1)),
        (HahnSeries.single ((p : ℤ) * n) ((x.coeff n) ^ p) : LaurentSeries R).coeff k := by
  have hp : p.Prime := Fact.out
  set M : ℤ := max 1 (|k| + 1)
  set a : LaurentSeries R := HahnSeries.truncLT M x
  set b : LaurentSeries R := x - a
  have hxab : x = a + b := (add_sub_cancel a x).symm
  have hb_coeff : (b ^ p).coeff k = 0 := by
    rcases eq_or_ne b 0 with hb0 | hb0
    · simp [hb0, hp.ne_zero]
    · have hM_le_ord : M ≤ b.order := by
        by_contra hlt
        push Not at hlt
        exact HahnSeries.coeff_order_eq_zero.not.mpr hb0
          (by simp [b, a, HahnSeries.coeff_truncLT_of_lt hlt x])
      have hM_le_top : (M : WithTop ℤ) ≤ b.orderTop := by
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hb0]
        exact WithTop.coe_le_coe.mpr hM_le_ord
      have hpow_top : (p • (M : WithTop ℤ)) ≤ (b ^ p).orderTop :=
        le_trans (nsmul_le_nsmul_right hM_le_top p) HahnSeries.orderTop_nsmul_le_orderTop_pow
      have hk_lt : (k : WithTop ℤ) < (b ^ p).orderTop := by
        refine lt_of_lt_of_le ?_ hpow_top
        rw [← WithTop.coe_nsmul]
        refine WithTop.coe_lt_coe.mpr ?_
        have hM1 : 1 ≤ M := le_max_left _ _
        have hkM : k < M := by
          have : k ≤ |k| := le_abs_self k
          have : |k| + 1 ≤ M := le_max_right _ _
          omega
        have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        change k < (p : ℤ) * M
        nlinarith
      exact HahnSeries.coeff_eq_zero_of_lt_orderTop hk_lt
  have ha_eq : a = ∑ n ∈ Finset.Ico x.order M, HahnSeries.single n (x.coeff n) := by
    ext n
    rw [HahnSeries.coeff_sum]
    by_cases hnM : n < M
    · rw [show a.coeff n = x.coeff n from HahnSeries.coeff_truncLT_of_lt hnM x]
      by_cases hxo : x.order ≤ n
      · have hnS : n ∈ Finset.Ico x.order M := Finset.mem_Ico.mpr ⟨hxo, hnM⟩
        rw [Finset.sum_eq_single n
          (fun m _ hmn ↦ HahnSeries.coeff_single_of_ne (Ne.symm hmn))
          (fun hnot ↦ (hnot hnS).elim), HahnSeries.coeff_single_same]
      · push Not at hxo
        have hnS : n ∉ Finset.Ico x.order M := by simp [Finset.mem_Ico, not_le.mpr hxo]
        rw [Finset.sum_eq_zero fun m hm ↦ HahnSeries.coeff_single_of_ne
          (by rintro rfl; exact hnS hm)]
        rcases eq_or_ne x 0 with rfl | hx0
        · simp
        · refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
          rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0]
          exact WithTop.coe_lt_coe.mpr hxo
    · push Not at hnM
      rw [show a.coeff n = 0 from HahnSeries.coeff_truncLT_of_le hnM x]
      symm
      refine Finset.sum_eq_zero fun m hm ↦ HahnSeries.coeff_single_of_ne ?_
      have hmM : m < M := (Finset.mem_Ico.mp hm).2
      omega
  calc (x ^ p).coeff k
    _ = (a ^ p + b ^ p).coeff k := by rw [hxab, add_pow_char]
    _ = (a ^ p).coeff k := by simp [hb_coeff]
    _ = (∑ n ∈ Finset.Ico x.order M, (HahnSeries.single n (x.coeff n) : LaurentSeries R) ^ p).coeff
          k := by rw [ha_eq, sum_pow_char]
    _ = ∑ n ∈ Finset.Ico x.order M,
          (HahnSeries.single ((p : ℤ) * n) ((x.coeff n) ^ p) : LaurentSeries R).coeff k := by
        rw [HahnSeries.coeff_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [HahnSeries.single_pow, nsmul_eq_mul]

/-- In characteristic `p`, the `(p * i)`-th coefficient of `x ^ p` in `LaurentSeries R` is
`(x.coeff i) ^ p`. -/
@[simp, grind =]
theorem coeff_pow_char {p : ℕ} {R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (x : LaurentSeries R) (i : ℤ) :
    (x ^ p).coeff ((p : ℤ) * i) = (x.coeff i) ^ p := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [coeff_pow_char_trunc_sum]
  set M : ℤ := max 1 (|(p : ℤ) * i| + 1)
  have hiM : i < M := by
    have h1 : i ≤ |i| := le_abs_self i
    have h2 : |i| ≤ |(p : ℤ) * i| := by
      rw [abs_mul, Nat.abs_cast]
      have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.pos
      nlinarith [abs_nonneg i]
    have h3 : |(p : ℤ) * i| + 1 ≤ M := le_max_right _ _
    omega
  by_cases hxo : x.order ≤ i
  · have hiS : i ∈ Finset.Ico x.order M := Finset.mem_Ico.mpr ⟨hxo, hiM⟩
    rw [Finset.sum_eq_single i (fun n _ hni ↦ HahnSeries.coeff_single_of_ne ?_)
      (fun hnot ↦ (hnot hiS).elim), HahnSeries.coeff_single_same]
    exact fun heq ↦ hni (mul_left_cancel₀ hp0 heq.symm)
  · push Not at hxo
    have hxi : x.coeff i = 0 := by
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · refine HahnSeries.coeff_eq_zero_of_lt_orderTop ?_
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0]
        exact WithTop.coe_lt_coe.mpr hxo
    rw [hxi, zero_pow hp.ne_zero]
    refine Finset.sum_eq_zero fun n hn ↦ HahnSeries.coeff_single_of_ne ?_
    have hn_ge : x.order ≤ n := (Finset.mem_Ico.mp hn).1
    exact fun heq ↦ (by omega : n ≠ i) (mul_left_cancel₀ hp0 heq.symm)

/-- In characteristic `p`, every coefficient of `x ^ p` at an exponent `j` not divisible by `p`
vanishes. -/
theorem coeff_pow_char_of_not_dvd {p : ℕ} {R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (x : LaurentSeries R) {j : ℤ} (hj : ¬ (p : ℤ) ∣ j) :
    (x ^ p).coeff j = 0 := by
  rw [coeff_pow_char_trunc_sum]
  refine Finset.sum_eq_zero fun n _ ↦ HahnSeries.coeff_single_of_ne ?_
  rintro rfl
  exact hj (dvd_mul_right (p : ℤ) n)

/-- Over a finite field `F` of characteristic `p`, the Frobenius endomorphism `frobenius F p` is
bijective. -/
theorem frobenius_bijective_of_finite (p : ℕ) (F : Type*) [Field F] [CharP F p] [Fact p.Prime]
    [Finite F] :
    Function.Bijective (frobenius F p) :=
  Finite.injective_iff_bijective.mp (RingHom.injective (frobenius F p))

/-- Over any field `F` of prime characteristic `p`, the Frobenius endomorphism on
`LaurentSeries F` is injective. -/
theorem frobenius_laurentSeries_injective (p : ℕ) (F : Type*) [Field F] [CharP F p]
    [Fact p.Prime] :
    Function.Injective (frobenius (LaurentSeries F) p) :=
  RingHom.injective (frobenius (LaurentSeries F) p)

/-- Over any field `F` of prime characteristic `p`, the Frobenius endomorphism on
`LaurentSeries F` is not surjective, as `laurentT F` has no `p`-th root. -/
theorem not_surjective_frobenius_laurentSeries (p : ℕ) (F : Type*) [Field F] [CharP F p]
    [Fact p.Prime] :
    ¬ Function.Surjective (frobenius (LaurentSeries F) p) := by
  intro hsurj
  obtain ⟨y, hy⟩ := hsurj (laurentT F)
  have hp : p.Prime := Fact.out
  have hndvd : ¬ (p : ℤ) ∣ 1 := by
    intro hdvd
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    omega
  have hc1 : (y ^ p).coeff 1 = 0 := coeff_pow_char_of_not_dvd y hndvd
  have hc2 : (y ^ p).coeff 1 = 1 := by
    change (frobenius (LaurentSeries F) p y).coeff 1 = 1
    rw [hy]; simp
  exact one_ne_zero (hc2.symm.trans hc1)

/-- Over a perfect field `F` of prime characteristic `p` (in particular any finite field), a
Laurent series lies in the image of `frobenius (LaurentSeries F) p` if and only if all of its
coefficients at indices not divisible by `p` vanish. -/
theorem mem_range_frobenius_laurentSeries_iff {p : ℕ} {F : Type*} [Field F] [CharP F p]
    [Fact p.Prime] [PerfectField F] (x : LaurentSeries F) :
    x ∈ Set.range (frobenius (LaurentSeries F) p) ↔
      ∀ j : ℤ, ¬ (p : ℤ) ∣ j → x.coeff j = 0 := by
  have hp : p.Prime := Fact.out
  have : ExpChar F p := ExpChar.prime hp
  constructor
  · rintro ⟨y, rfl⟩ j hj
    exact coeff_pow_char_of_not_dvd y hj
  · intro hx
    let g : ℤ → F := fun i ↦ (frobeniusEquiv F p).symm (x.coeff ((p : ℤ) * i))
    have hbdd : BddBelow (Function.support g) := by
      refine ⟨min 0 x.order, fun i hi ↦ ?_⟩
      rw [Function.mem_support] at hi
      have hxc : x.coeff ((p : ℤ) * i) ≠ 0 := fun h0 ↦ hi (by simp [g, h0])
      have hord : x.order ≤ (p : ℤ) * i := HahnSeries.order_le_of_coeff_ne_zero hxc
      have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp.pos
      by_cases hi0 : 0 ≤ i
      · exact le_trans (min_le_left 0 x.order) hi0
      · push Not at hi0
        exact le_trans (min_le_right 0 x.order) (le_trans hord (by nlinarith))
    refine ⟨HahnSeries.ofSuppBddBelow g hbdd, ?_⟩
    ext j
    change ((HahnSeries.ofSuppBddBelow g hbdd) ^ p).coeff j = x.coeff j
    by_cases hdj : (p : ℤ) ∣ j
    · obtain ⟨i, rfl⟩ := hdj
      rw [coeff_pow_char, HahnSeries.coeff_ofSuppBddBelow]
      exact frobeniusEquiv_symm_pow_p F p (x.coeff ((p : ℤ) * i))
    · rw [coeff_pow_char_of_not_dvd _ hdj, hx j hdj]

/-- If `d : LaurentSeries F` has negative `t`-adic order and `p` is prime, then `d ^ p - d`
is nonzero and has `t`-adic order `p * d.order`. -/
theorem artinSchreier_order_of_neg {p : ℕ} {F : Type*} [Field F] [Fact p.Prime]
    {d : LaurentSeries F} (hd : d.order < 0) :
    d ^ p - d ≠ 0 ∧ (d ^ p - d).order = (p : ℤ) * d.order := by
  have hp : p.Prime := Fact.out
  have htop : (d ^ p - d).orderTop = (((p : ℤ) * d.order : ℤ) : WithTop ℤ) :=
    TauCeti.laurentSeries_orderTop_pow_sub_self_of_order_neg hp.one_lt hd
  have hne : d ^ p - d ≠ 0 := by
    rw [← HahnSeries.orderTop_ne_top, htop]
    exact WithTop.coe_ne_top
  refine ⟨hne, ?_⟩
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at htop
  exact WithTop.coe_eq_coe.mp htop

/-- Corollary of `artinSchreier_order_of_neg`: when `d.order < 0` and `p` is prime, `(p : ℤ)`
divides `(d ^ p - d).order`. -/
theorem dvd_artinSchreier_order_of_neg {p : ℕ} {F : Type*} [Field F] [Fact p.Prime]
    {d : LaurentSeries F} (hd : d.order < 0) :
    (p : ℤ) ∣ (d ^ p - d).order := by
  rw [(artinSchreier_order_of_neg hd).2]
  exact dvd_mul_right (p : ℤ) d.order

/-! ### 3. The `p`-th-Powers-Omitting `t`-adic Valuation -/

/-- The subset `{i ∈ x.support | ¬ (p : ℤ) ∣ i}` of support exponents not divisible by `p`. -/
def pOmitSupport (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) : Set ℤ :=
  {i ∈ x.support | ¬ (p : ℤ) ∣ i}

/-- Definitional unfolding of `pOmitSupport`. -/
theorem pOmitSupport_def (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) :
    pOmitSupport p x = {i ∈ x.support | ¬ (p : ℤ) ∣ i} := by rfl

/-- Membership characterization for `pOmitSupport`. -/
@[simp, grind =]
theorem mem_pOmitSupport_iff {p : ℕ} {R : Type*} [Zero R] {x : LaurentSeries R} {i : ℤ} :
    i ∈ pOmitSupport p x ↔ x.coeff i ≠ 0 ∧ ¬ (p : ℤ) ∣ i := by
  simp [pOmitSupport, HahnSeries.mem_support]

/-- `pOmitSupport p x` is well-founded, being a subset of the well-founded support `x.support`. -/
theorem isWF_pOmitSupport (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) :
    (pOmitSupport p x).IsWF :=
  x.isWF_support.mono fun _ h ↦ h.1

/-- The `p`-th-powers-omitting `t`-adic valuation `pOmitVal p x : WithTop ℤ`, equal to the minimum
exponent `i` with `x.coeff i ≠ 0` and `¬ (p : ℤ) ∣ i`, or `⊤` when no such exponent exists. -/
noncomputable def pOmitVal (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) : WithTop ℤ := by
  classical
  exact if h : (pOmitSupport p x).Nonempty then ((isWF_pOmitSupport p x).min h : WithTop ℤ) else ⊤

/-- Definitional unfolding of `pOmitVal`. -/
theorem pOmitVal_def (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) :
    pOmitVal p x = (by
      classical
      exact if h : (pOmitSupport p x).Nonempty then
        ((isWF_pOmitSupport p x).min h : WithTop ℤ)
      else ⊤) := by rfl

/-- `pOmitVal` of `0` is `⊤`. -/
@[simp, grind =]
theorem pOmitVal_zero (p : ℕ) {R : Type*} [Zero R] :
    pOmitVal p (0 : LaurentSeries R) = ⊤ := by
  have hempty : ¬ (pOmitSupport p (0 : LaurentSeries R)).Nonempty := by
    rintro ⟨i, hi⟩; simp at hi
  simp [pOmitVal, hempty]

/-- `pOmitVal p x = ⊤` if and only if every coefficient at an exponent not divisible by `p`
vanishes. -/
theorem pOmitVal_eq_top_iff {p : ℕ} {R : Type*} [Zero R] (x : LaurentSeries R) :
    pOmitVal p x = ⊤ ↔ ∀ i : ℤ, ¬ (p : ℤ) ∣ i → x.coeff i = 0 := by
  classical
  rw [pOmitVal_def]
  split_ifs with h
  · simp only [WithTop.coe_ne_top, false_iff]
    obtain ⟨i, hi⟩ := h
    rw [mem_pOmitSupport_iff] at hi
    exact fun hall ↦ hi.1 (hall i hi.2)
  · simp only [true_iff]
    intro i hdvd
    by_contra hne
    exact h ⟨i, mem_pOmitSupport_iff.mpr ⟨hne, hdvd⟩⟩

/-- Over a perfect field `F` of characteristic `p`, `pOmitVal p x = ⊤` if and only if `x` lies in
the image of `frobenius (LaurentSeries F) p`. -/
theorem pOmitVal_eq_top_iff_mem_range_frobenius {p : ℕ} {F : Type*} [Field F] [CharP F p]
    [Fact p.Prime] [PerfectField F] (x : LaurentSeries F) :
    pOmitVal p x = ⊤ ↔ x ∈ Set.range (frobenius (LaurentSeries F) p) := by
  rw [pOmitVal_eq_top_iff, mem_range_frobenius_laurentSeries_iff]

/-- Characterization of `pOmitVal p x = (m : WithTop ℤ)`: `m` is the least exponent not divisible
by `p` at which `x` has a nonzero coefficient. -/
theorem pOmitVal_eq_coe_iff {p : ℕ} {R : Type*} [Zero R] {x : LaurentSeries R} {m : ℤ} :
    pOmitVal p x = (m : WithTop ℤ) ↔
      (x.coeff m ≠ 0 ∧ ¬ (p : ℤ) ∣ m) ∧ ∀ i : ℤ, i < m → ¬ (p : ℤ) ∣ i → x.coeff i = 0 := by
  classical
  rw [pOmitVal_def]
  constructor
  · intro hval
    split_ifs at hval with h
    · rw [WithTop.coe_eq_coe] at hval
      subst hval
      have hmem := (isWF_pOmitSupport p x).min_mem h
      rw [mem_pOmitSupport_iff] at hmem
      refine ⟨hmem, fun i hlt hdvd ↦ ?_⟩
      by_contra hne
      exact (isWF_pOmitSupport p x).not_lt_min h (mem_pOmitSupport_iff.mpr ⟨hne, hdvd⟩) hlt
    · exact absurd hval WithTop.top_ne_coe
  · rintro ⟨hm, hmin⟩
    have hne : (pOmitSupport p x).Nonempty := ⟨m, mem_pOmitSupport_iff.mpr hm⟩
    split_ifs
    rw [WithTop.coe_eq_coe]
    refine le_antisymm ((isWF_pOmitSupport p x).min_le hne (mem_pOmitSupport_iff.mpr hm)) ?_
    by_contra hlt
    push Not at hlt
    have hmem := (isWF_pOmitSupport p x).min_mem hne
    rw [mem_pOmitSupport_iff] at hmem
    exact hmem.1 (hmin _ hlt hmem.2)

/-- Any nonzero coefficient at an exponent `i` not divisible by `p` bounds `pOmitVal p x` above. -/
theorem pOmitVal_le_of_coeff_ne_zero {p : ℕ} {R : Type*} [Zero R] {x : LaurentSeries R} {i : ℤ}
    (hcoeff : x.coeff i ≠ 0) (hdvd : ¬ (p : ℤ) ∣ i) :
    pOmitVal p x ≤ (i : WithTop ℤ) := by
  classical
  have hne : (pOmitSupport p x).Nonempty := ⟨i, mem_pOmitSupport_iff.mpr ⟨hcoeff, hdvd⟩⟩
  rw [pOmitVal_def]
  split_ifs
  rw [WithTop.coe_le_coe]
  exact (isWF_pOmitSupport p x).min_le hne (mem_pOmitSupport_iff.mpr ⟨hcoeff, hdvd⟩)

/-- At any exponent `i < pOmitVal p x` not divisible by `p`, the coefficient `x.coeff i` is `0`. -/
theorem coeff_eq_zero_of_lt_pOmitVal {p : ℕ} {R : Type*} [Zero R] {x : LaurentSeries R} {i : ℤ}
    (hi : (i : WithTop ℤ) < pOmitVal p x) (hdvd : ¬ (p : ℤ) ∣ i) :
    x.coeff i = 0 := by
  by_contra hne
  exact not_le_of_gt hi (pOmitVal_le_of_coeff_ne_zero hne hdvd)

/-- `pOmitVal p x` depends only on the supports at exponents not divisible by `p`. -/
theorem pOmitVal_congr_support {p : ℕ} {R S : Type*} [Zero R] [Zero S] {x : LaurentSeries R}
    {y : LaurentSeries S} (h : pOmitSupport p x = pOmitSupport p y) :
    pOmitVal p x = pOmitVal p y := by
  classical
  rw [pOmitVal_def, pOmitVal_def]
  split_ifs with hx hy hy
  · rw [WithTop.coe_eq_coe]
    exact le_antisymm (Set.IsWF.min_le_min_of_subset h.ge)
      (Set.IsWF.min_le_min_of_subset h.le)
  · exact (hy (h ▸ hx)).elim
  · exact (hx (h.symm ▸ hy)).elim
  · rfl

/-- Negation preserves `pOmitVal`. -/
@[simp, grind =]
theorem pOmitVal_neg {p : ℕ} {R : Type*} [AddGroup R] (x : LaurentSeries R) :
    pOmitVal p (-x) = pOmitVal p x := by
  refine pOmitVal_congr_support ?_
  ext i; simp

/-- Adding a series with `pOmitVal = ⊤` on the left does not change `pOmitVal`. -/
theorem pOmitVal_add_of_eq_top_left {p : ℕ} {R : Type*} [AddCommGroup R]
    {x y : LaurentSeries R} (hx : pOmitVal p x = ⊤) :
    pOmitVal p (x + y) = pOmitVal p y := by
  refine pOmitVal_congr_support ?_
  ext i
  simp only [mem_pOmitSupport_iff, HahnSeries.coeff_add]
  constructor
  · rintro ⟨hne, hdvd⟩
    rw [(pOmitVal_eq_top_iff x).mp hx i hdvd, zero_add] at hne
    exact ⟨hne, hdvd⟩
  · rintro ⟨hne, hdvd⟩
    rw [(pOmitVal_eq_top_iff x).mp hx i hdvd, zero_add]
    exact ⟨hne, hdvd⟩

/-- Adding a series with `pOmitVal = ⊤` on the right does not change `pOmitVal`. -/
theorem pOmitVal_add_of_eq_top_right {p : ℕ} {R : Type*} [AddCommGroup R]
    {x y : LaurentSeries R} (hy : pOmitVal p y = ⊤) :
    pOmitVal p (x + y) = pOmitVal p x := by
  rw [add_comm]
  exact pOmitVal_add_of_eq_top_left hy

/-- Ultrametric inequality for `pOmitVal` under addition. -/
theorem pOmitVal_add_ge_min {p : ℕ} {R : Type*} [AddCommGroup R] (x y : LaurentSeries R) :
    min (pOmitVal p x) (pOmitVal p y) ≤ pOmitVal p (x + y) := by
  cases hxy : pOmitVal p (x + y) with
  | top => exact le_top
  | coe m =>
    obtain ⟨⟨hm_ne, hm_dvd⟩, _⟩ := pOmitVal_eq_coe_iff.mp hxy
    have hxy_ne : x.coeff m ≠ 0 ∨ y.coeff m ≠ 0 := by
      by_contra hboth
      push Not at hboth
      exact hm_ne (by simp [hboth.1, hboth.2])
    rcases hxy_ne with hx_ne | hy_ne
    · exact le_trans (min_le_left _ _) (pOmitVal_le_of_coeff_ne_zero hx_ne hm_dvd)
    · exact le_trans (min_le_right _ _) (pOmitVal_le_of_coeff_ne_zero hy_ne hm_dvd)

/-- Strict ultrametric equality for `pOmitVal` on `x + y` when `pOmitVal p x < pOmitVal p y`. -/
theorem pOmitVal_add_eq_left_of_lt {p : ℕ} {R : Type*} [AddCommGroup R]
    {x y : LaurentSeries R} (h : pOmitVal p x < pOmitVal p y) :
    pOmitVal p (x + y) = pOmitVal p x := by
  cases hx : pOmitVal p x with
  | top =>
    rw [hx] at h
    exact absurd h (not_lt_of_ge le_top)
  | coe m =>
    rw [hx] at h
    obtain ⟨⟨hxm_ne, hm_dvd⟩, hxmin⟩ := pOmitVal_eq_coe_iff.mp hx
    have hym : y.coeff m = 0 := coeff_eq_zero_of_lt_pOmitVal h hm_dvd
    refine pOmitVal_eq_coe_iff.mpr ⟨⟨by simp [hym, hxm_ne], hm_dvd⟩, fun i him hidvd ↦ ?_⟩
    have hxi : x.coeff i = 0 := hxmin i him hidvd
    have hyi : y.coeff i = 0 :=
      coeff_eq_zero_of_lt_pOmitVal (lt_trans (WithTop.coe_lt_coe.mpr him) h) hidvd
    simp [hxi, hyi]

/-- Strict ultrametric equality for `pOmitVal` on `x + y` when `pOmitVal p y < pOmitVal p x`. -/
theorem pOmitVal_add_eq_right_of_lt {p : ℕ} {R : Type*} [AddCommGroup R]
    {x y : LaurentSeries R} (h : pOmitVal p y < pOmitVal p x) :
    pOmitVal p (x + y) = pOmitVal p y := by
  rw [add_comm]
  exact pOmitVal_add_eq_left_of_lt h

/-- Strict ultrametric equality for `pOmitVal` on `x - y` when `pOmitVal p x < pOmitVal p y`. -/
theorem pOmitVal_sub_eq_left_of_lt {p : ℕ} {R : Type*} [AddCommGroup R]
    {x y : LaurentSeries R} (h : pOmitVal p x < pOmitVal p y) :
    pOmitVal p (x - y) = pOmitVal p x := by
  rw [sub_eq_add_neg]
  exact pOmitVal_add_eq_left_of_lt (by simpa using h)

/-- Strict ultrametric equality for `pOmitVal` on `x - y` when `pOmitVal p y < pOmitVal p x`. -/
theorem pOmitVal_sub_eq_right_of_lt {p : ℕ} {R : Type*} [AddCommGroup R]
    {x y : LaurentSeries R} (h : pOmitVal p y < pOmitVal p x) :
    pOmitVal p (x - y) = pOmitVal p y := by
  rw [sub_eq_add_neg, pOmitVal_add_eq_right_of_lt (by simpa using h), pOmitVal_neg]

/-- The ordinary `WithTop ℤ`-valued order `x.orderTop` is bounded above by `pOmitVal p x`. -/
theorem orderTop_le_pOmitVal {p : ℕ} {R : Type*} [Zero R] (x : LaurentSeries R) :
    x.orderTop ≤ pOmitVal p x := by
  cases hx : pOmitVal p x with
  | top => exact le_top
  | coe D =>
    obtain ⟨⟨hD_ne, _⟩, _⟩ := pOmitVal_eq_coe_iff.mp hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hD_ne rfl
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx0, WithTop.coe_le_coe]
    exact HahnSeries.order_le_of_coeff_ne_zero hD_ne

/-- Whenever `pOmitVal p x = (D : WithTop ℤ)`, `x` is nonzero and `x.order ≤ D`. -/
theorem order_le_of_pOmitVal_eq_coe {p : ℕ} {R : Type*} [Zero R] {x : LaurentSeries R} {D : ℤ}
    (hD : pOmitVal p x = (D : WithTop ℤ)) :
    x.order ≤ D := by
  obtain ⟨⟨hD_ne, _⟩, _⟩ := pOmitVal_eq_coe_iff.mp hD
  exact HahnSeries.order_le_of_coeff_ne_zero hD_ne

/-- When `x ≠ 0` and `¬ (p : ℤ) ∣ x.order`, `pOmitVal p x` coincides with `x.orderTop`. -/
theorem pOmitVal_eq_orderTop_of_not_dvd_order {p : ℕ} {R : Type*} [Zero R] {x : LaurentSeries R}
    (hx : x ≠ 0) (hndvd : ¬ (p : ℤ) ∣ x.order) :
    pOmitVal p x = x.orderTop := by
  refine le_antisymm ?_ (orderTop_le_pOmitVal x)
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx]
  exact pOmitVal_le_of_coeff_ne_zero (HahnSeries.coeff_order_eq_zero.not.mpr hx) hndvd

/-- When `x ≠ 0` and `(p : ℤ) ∣ x.order`, `x.orderTop` is strictly smaller than `pOmitVal p x`. -/
theorem orderTop_lt_pOmitVal_of_dvd_order {p : ℕ} {R : Type*} [Zero R] {x : LaurentSeries R}
    (hx : x ≠ 0) (hdvd : (p : ℤ) ∣ x.order) :
    x.orderTop < pOmitVal p x := by
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx]
  cases hv : pOmitVal p x with
  | top => exact WithTop.coe_lt_top x.order
  | coe D =>
    rw [WithTop.coe_lt_coe]
    have hle : x.order ≤ D := order_le_of_pOmitVal_eq_coe hv
    have hne : x.order ≠ D := by
      rintro rfl
      exact (pOmitVal_eq_coe_iff.mp hv).1.2 hdvd
    exact lt_of_le_of_ne hle hne

/-- In characteristic `p`, every `p`-th power `x ^ p` has `pOmitVal p (x ^ p) = ⊤`. -/
@[simp, grind =]
theorem pOmitVal_pow_char {p : ℕ} {R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (x : LaurentSeries R) :
    pOmitVal p (x ^ p) = ⊤ :=
  (pOmitVal_eq_top_iff (x ^ p)).mpr fun _ hi ↦ coeff_pow_char_of_not_dvd x hi

/-- In characteristic `p`, the Artin–Schreier map preserves `pOmitVal`:
`pOmitVal p (x ^ p - x) = pOmitVal p x`. -/
@[simp, grind =]
theorem pOmitVal_artinSchreier {p : ℕ} {R : Type*} [CommRing R] [CharP R p] [Fact p.Prime]
    (x : LaurentSeries R) :
    pOmitVal p (x ^ p - x) = pOmitVal p x := by
  rw [← pOmitVal_neg x]
  refine pOmitVal_congr_support ?_
  ext i
  simp only [mem_pOmitSupport_iff, HahnSeries.coeff_sub, HahnSeries.coeff_neg]
  constructor
  · rintro ⟨hne, hdvd⟩
    rw [coeff_pow_char_of_not_dvd x hdvd, zero_sub] at hne
    exact ⟨hne, hdvd⟩
  · rintro ⟨hne, hdvd⟩
    rw [coeff_pow_char_of_not_dvd x hdvd, zero_sub]
    exact ⟨hne, hdvd⟩

/-! ### 4. Exponent Divisibility Decomposition and Non-Valuation Witnesses -/

/-- The component of `x : LaurentSeries R` retaining only monomials whose exponent is divisible
by `p`. -/
noncomputable def pMulPart (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) : LaurentSeries R :=
  HahnSeries.ofSuppBddBelow (fun i : ℤ ↦ if (p : ℤ) ∣ i then x.coeff i else 0)
    ⟨x.order, fun i hi ↦ by
      rw [Function.mem_support] at hi
      split_ifs at hi
      · exact HahnSeries.order_le_of_coeff_ne_zero hi
      · exact (hi rfl).elim⟩

/-- Definitional unfolding of `pMulPart`. -/
theorem pMulPart_def (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) :
    (pMulPart p x).coeff = fun i : ℤ ↦ if (p : ℤ) ∣ i then x.coeff i else 0 :=
  HahnSeries.coeff_ofSuppBddBelow

/-- Coefficient formula for `pMulPart p x`. -/
@[simp, grind =]
theorem coeff_pMulPart (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) (i : ℤ) :
    (pMulPart p x).coeff i = if (p : ℤ) ∣ i then x.coeff i else 0 :=
  congrFun (pMulPart_def p x) i

/-- Every exponent in the support of `pMulPart p x` is divisible by `p`. -/
theorem dvd_of_mem_support_pMulPart {p : ℕ} {R : Type*} [Zero R] {x : LaurentSeries R} {i : ℤ}
    (hi : i ∈ (pMulPart p x).support) :
    (p : ℤ) ∣ i := by
  rw [HahnSeries.mem_support, coeff_pMulPart] at hi
  by_contra hndvd
  simp [hndvd] at hi

/-- The component of `x : LaurentSeries R` retaining only monomials whose exponent is not
divisible by `p`. -/
noncomputable def pNonMulPart (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) :
    LaurentSeries R :=
  HahnSeries.ofSuppBddBelow (fun i : ℤ ↦ if (p : ℤ) ∣ i then 0 else x.coeff i)
    ⟨x.order, fun i hi ↦ by
      rw [Function.mem_support] at hi
      split_ifs at hi
      · exact (hi rfl).elim
      · exact HahnSeries.order_le_of_coeff_ne_zero hi⟩

/-- Definitional unfolding of `pNonMulPart`. -/
theorem pNonMulPart_def (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) :
    (pNonMulPart p x).coeff = fun i : ℤ ↦ if (p : ℤ) ∣ i then 0 else x.coeff i :=
  HahnSeries.coeff_ofSuppBddBelow

/-- Coefficient formula for `pNonMulPart p x`. -/
@[simp, grind =]
theorem coeff_pNonMulPart (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) (i : ℤ) :
    (pNonMulPart p x).coeff i = if (p : ℤ) ∣ i then 0 else x.coeff i :=
  congrFun (pNonMulPart_def p x) i

/-- The support of `pNonMulPart p x` is precisely `pOmitSupport p x`. -/
@[simp]
theorem support_pNonMulPart (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) :
    (pNonMulPart p x).support = pOmitSupport p x := by
  ext i
  simp only [HahnSeries.mem_support, coeff_pNonMulPart, mem_pOmitSupport_iff]
  split_ifs with hdvd <;> simp [hdvd]

/-- Canonical decomposition `x = pMulPart p x + pNonMulPart p x`. -/
theorem eq_pMulPart_add_pNonMulPart (p : ℕ) {R : Type*} [AddCommMonoid R] (x : LaurentSeries R) :
    x = pMulPart p x + pNonMulPart p x := by
  ext i
  simp only [HahnSeries.coeff_add, coeff_pMulPart, coeff_pNonMulPart]
  split_ifs <;> simp

/-- `pMulPart p x` has `pOmitVal` equal to `⊤`. -/
@[simp, grind =]
theorem pOmitVal_pMulPart (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) :
    pOmitVal p (pMulPart p x) = ⊤ :=
  (pOmitVal_eq_top_iff _).mpr fun i hi ↦ by simp [hi]

/-- The `WithTop ℤ`-valued order of `pNonMulPart p x` equals `pOmitVal p x`. -/
@[simp, grind =]
theorem orderTop_pNonMulPart (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) :
    (pNonMulPart p x).orderTop = pOmitVal p x := by
  classical
  rw [HahnSeries.orderTop, pOmitVal_def]
  split_ifs with hzero hsupp hsupp
  · exfalso
    rw [← support_pNonMulPart, hzero] at hsupp
    simp at hsupp
  · rfl
  · rw [WithTop.coe_eq_coe]
    have hsub : (pNonMulPart p x).support = pOmitSupport p x := support_pNonMulPart p x
    exact le_antisymm (Set.IsWF.min_le_min_of_subset hsub.ge)
      (Set.IsWF.min_le_min_of_subset hsub.le)
  · exfalso
    exact hsupp (support_pNonMulPart p x ▸ HahnSeries.support_nonempty_iff.mpr hzero)

/-- `pNonMulPart p x` has the same `pOmitVal` as `x`. -/
@[simp, grind =]
theorem pOmitVal_pNonMulPart (p : ℕ) {R : Type*} [Zero R] (x : LaurentSeries R) :
    pOmitVal p (pNonMulPart p x) = pOmitVal p x := by
  refine pOmitVal_congr_support ?_
  ext i
  simp only [mem_pOmitSupport_iff, coeff_pNonMulPart]
  split_ifs with hdvd <;> simp [hdvd]

/-- When `x ≠ 0` and `(p : ℤ) ∣ x.order`, `pMulPart p x` is nonzero and has the same `t`-adic
order as `x`. -/
theorem order_pMulPart_eq_of_dvd {p : ℕ} {R : Type*} [Zero R] {x : LaurentSeries R} (hx : x ≠ 0)
    (hdvd : (p : ℤ) ∣ x.order) :
    pMulPart p x ≠ 0 ∧ (pMulPart p x).order = x.order := by
  have hc : (pMulPart p x).coeff x.order ≠ 0 := by
    rw [coeff_pMulPart, ite_eq_left_iff.mpr fun h ↦ (h hdvd).elim]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hx
  have hne : pMulPart p x ≠ 0 := fun h0 ↦ hc (by rw [h0]; rfl)
  refine ⟨hne, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) ?_⟩
  have hmem : (pMulPart p x).coeff (pMulPart p x).order ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.mpr hne
  rw [coeff_pMulPart] at hmem
  split_ifs at hmem with hdvd'
  · exact HahnSeries.order_le_of_coeff_ne_zero hmem
  · exact (hmem rfl).elim

/-- `pOmitVal` of `1 : LaurentSeries R` is `⊤`, showing that `pOmitVal p x = ⊤` does not imply
`x = 0` over a nontrivial semiring. -/
@[simp, grind =]
theorem pOmitVal_one {p : ℕ} {R : Type*} [Semiring R] :
    pOmitVal p (1 : LaurentSeries R) = ⊤ := by
  rw [pOmitVal_eq_top_iff]
  intro i hdvd
  have hi0 : i ≠ 0 := fun h0 ↦ hdvd (h0 ▸ dvd_zero (p : ℤ))
  simp [HahnSeries.coeff_one, hi0]

/-- `pOmitVal` of the indeterminate `laurentT R` over a nontrivial semiring is `1` for any prime
`p`. -/
@[simp, grind =]
theorem pOmitVal_laurentT {p : ℕ} [Fact p.Prime] (R : Type*) [Semiring R] [Nontrivial R] :
    pOmitVal p (laurentT R) = 1 := by
  have hp : p.Prime := Fact.out
  have hndvd : ¬ (p : ℤ) ∣ 1 := by
    intro hdvd
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
    have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    omega
  refine pOmitVal_eq_coe_iff.mpr ⟨⟨by simp, hndvd⟩, fun i hi _ ↦ ?_⟩
  simp [show i ≠ 1 by omega]

/-- `pOmitVal` fails to be a group homomorphism on `(LaurentSeries R)ˣ`: for `t = laurentT R`,
`pOmitVal p (t * t ^ (p - 1)) = ⊤` while `pOmitVal p t + pOmitVal p (t ^ (p - 1)) = p ≠ ⊤`. -/
theorem pOmitVal_not_additive_mul (p : ℕ) (R : Type*) [CommRing R] [Nontrivial R]
    [Fact p.Prime] :
    pOmitVal p (laurentT R * laurentT R ^ (p - 1)) ≠
      pOmitVal p (laurentT R) + pOmitVal p (laurentT R ^ (p - 1)) := by
  have hp : p.Prime := Fact.out
  have hmul : laurentT R * laurentT R ^ (p - 1) = laurentT R ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.pos]
  have hlhs : pOmitVal p (laurentT R * laurentT R ^ (p - 1)) = ⊤ := by
    rw [hmul, laurentT_pow, pOmitVal_eq_top_iff]
    intro i hdvd
    exact HahnSeries.coeff_single_of_ne fun hip ↦ hdvd (hip ▸ dvd_refl (p : ℤ))
  have hrhs_sub : pOmitVal p (laurentT R ^ (p - 1)) = (((p - 1 : ℕ) : ℤ) : WithTop ℤ) := by
    rw [laurentT_pow]
    have hndvd : ¬ (p : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
      intro hdvd
      have hpos : (0 : ℤ) < ((p - 1 : ℕ) : ℤ) := by have := hp.two_le; omega
      have hle : (p : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := Int.le_of_dvd hpos hdvd
      omega
    refine pOmitVal_eq_coe_iff.mpr ⟨⟨by simp, hndvd⟩, fun i hi _ ↦ ?_⟩
    exact HahnSeries.coeff_single_of_ne (by omega)
  rw [hlhs, pOmitVal_laurentT, hrhs_sub]
  change (⊤ : WithTop ℤ) ≠ ((1 : ℤ) : WithTop ℤ) + (((p - 1 : ℕ) : ℤ) : WithTop ℤ)
  rw [← WithTop.coe_add]
  exact WithTop.top_ne_coe

end Papers.arxiv_2408_13900

end
