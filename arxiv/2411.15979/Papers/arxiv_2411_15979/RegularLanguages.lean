module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, Cheng Zhang,
   Marco Gaboardi, "Kleene algebra with commutativity conditions is undecidable",
   arXiv:2411.15979 (v1), https://arxiv.org/abs/2411.15979v1. Original paper copyright (c) 2024
   Arthur Azevedo de Amorim, Cheng Zhang, and Marco Gaboardi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15979.FreeAlgebras

/-!
# Regular Monoid Languages, Language Interpretation, Injectivity, and Biproducts

Power-set and regular monoid language Kleene algebras (`MonoidLang`, `RegMonoidLang`, `RegLang`),
the language interpretation `langHom : FreePreKA X →ₚₖ RegLang X` and its universal factorization
for star-continuous Kleene algebras, canonical injectivity theorems, and regular-language
biproduct operations (`inlL`, `inrL`, `projLeftL`, `projRightL`, `diagL`), formalized under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_15979.MonoidLang`, `Papers.arxiv_2411_15979.RegMonoidLang`,
  `Papers.arxiv_2411_15979.RegLang`: power-set and regular monoid language star-continuous
  Kleene algebras `𝒫M`, `ℒ'M`, and `ℒX`.
* `Papers.arxiv_2411_15979.langHom`, `Papers.arxiv_2411_15979.freeKAToRegLang`,
  `Papers.arxiv_2411_15979.exists_unique_factor_through_langHom`: language interpretations and
  universal factorization of star-continuous targets through `RegLang X`.
* `Papers.arxiv_2411_15979.RegLang.ofS_injective`,
  `Papers.arxiv_2411_15979.FreePreKA.ofS_injective`,
  `Papers.arxiv_2411_15979.FreeKA.ofS_injective`,
  `Papers.arxiv_2411_15979.freePreKA_map_incl_injective`,
  `Papers.arxiv_2411_15979.freeKA_map_incl_injective`,
  `Papers.arxiv_2411_15979.regLang_map_incl_injective`: canonical embeddings and subset
  injectivity (`rem:embeddings`).
* `Papers.arxiv_2411_15979.inlL`, `Papers.arxiv_2411_15979.inrL`,
  `Papers.arxiv_2411_15979.projLeftL`, `Papers.arxiv_2411_15979.projRightL`,
  `Papers.arxiv_2411_15979.diagL`: regular-language biproduct injections, projections, and
  diagonal map compatible with `langHom`.

## Source correspondence

* `arXiv:2411.15979v1`, Section 2.1 (`\label{rem:embeddings}`, `main.tex` lines 489–500):
  `RegLang.ofS_injective`, `FreePreKA.ofS_injective`, `FreeKA.ofS_injective`,
  `freePreKA_map_incl_injective`, `freeKA_map_incl_injective`, `regLang_map_incl_injective`.
* `arXiv:2411.15979v1`, Section 2.2 (`main.tex` lines 502–548, 602–616): `MonoidLang`,
  `RegMonoidLang`, `RegLang`, `langHom`, `freeKAToRegLang`, `langHom_surjective`,
  `exists_unique_factor_through_langHom`.
* `arXiv:2411.15979v1`, Section 3 (`main.tex` lines 701–725): `inlL`, `inrL`, `projLeftL`,
  `projRightL`, `diagL`.
-/

public section

namespace Papers.arxiv_2411_15979

open CategoryTheory
open scoped Computability

universe u v w

/-! ### Power-Set and Regular Monoid Languages (`𝒫M`, `ℒ'M`, `ℒX`) -/

/-- Power-set star-continuous Kleene algebra `𝒫M` over a monoid `M`. -/
@[ext]
structure MonoidLang (M : Type u) [Monoid M] : Type u where
  /-- Underlying subset of `M`. -/
  set : Set M

namespace MonoidLang

variable {M : Type u} [Monoid M]

/-- `SetLike` instance on `MonoidLang M`. -/
instance instSetLike : SetLike (MonoidLang M) M where
  coe L := L.set
  coe_injective A B h := by cases A; cases B; congr

/-- Natural power of a subset of `M` under pointwise multiplication. -/
@[expose] def npowSet : ℕ → Set M → Set M
  | 0, _ => {1}
  | n + 1, A => Set.image2 (· * ·) (npowSet n A) A

/-- Semiring structure on `MonoidLang M` (`0 = ∅`, `1 = {1}`, `+ = ∪`, `* = image2 (· * ·)`). -/
instance instSemiring : Semiring (MonoidLang M) where
  zero := ⟨∅⟩
  one := ⟨{1}⟩
  add A B := ⟨A.set ∪ B.set⟩
  mul A B := ⟨Set.image2 (· * ·) A.set B.set⟩
  nsmul n A := match n with | 0 => ⟨∅⟩ | _ + 1 => A
  nsmul_zero _ := rfl
  nsmul_succ n A := by
    cases n with
    | zero => exact MonoidLang.ext (Set.empty_union A.set).symm
    | succ _ => exact MonoidLang.ext (Set.union_self A.set).symm
  npow n A := ⟨npowSet n A.set⟩
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast n := if n = 0 then ⟨∅⟩ else ⟨{1}⟩
  natCast_zero := rfl
  natCast_succ n := by
    cases n with
    | zero => exact MonoidLang.ext (Set.empty_union {1}).symm
    | succ _ => exact MonoidLang.ext (Set.union_self {1}).symm
  add_assoc A B C := MonoidLang.ext (Set.union_assoc A.set B.set C.set)
  zero_add A := MonoidLang.ext (Set.empty_union A.set)
  add_zero A := MonoidLang.ext (Set.union_empty A.set)
  add_comm A B := MonoidLang.ext (Set.union_comm A.set B.set)
  mul_assoc _ _ _ := MonoidLang.ext (Set.image2_assoc mul_assoc)
  zero_mul _ := MonoidLang.ext Set.image2_empty_left
  mul_zero _ := MonoidLang.ext Set.image2_empty_right
  one_mul A := MonoidLang.ext (Set.image2_singleton_left.trans <| by simp)
  mul_one A := MonoidLang.ext (Set.image2_singleton_right.trans <| by simp)
  left_distrib _ _ _ := MonoidLang.ext Set.image2_union_right
  right_distrib _ _ _ := MonoidLang.ext Set.image2_union_left

/-- Idempotent semiring structure on `MonoidLang M`. -/
instance instIdemSemiring : IdemSemiring (MonoidLang M) :=
  IdemSemiring.ofSemiring fun A ↦ MonoidLang.ext (Set.union_self A.set)

/-- Kleene star `⋃ n : ℕ, A ^ n` on `MonoidLang M`. -/
instance instKStar : KStar (MonoidLang M) where
  kstar A := ⟨⋃ n : ℕ, npowSet n A.set⟩

@[simp] theorem coe_zero : ((0 : MonoidLang M) : Set M) = ∅ := rfl
@[simp] theorem coe_one : ((1 : MonoidLang M) : Set M) = {1} := rfl
@[simp] theorem coe_add (A B : MonoidLang M) :
    ((A + B : MonoidLang M) : Set M) = (A : Set M) ∪ (B : Set M) := rfl
theorem coe_mul (A B : MonoidLang M) :
    ((A * B : MonoidLang M) : Set M) = Set.image2 (· * ·) (A : Set M) (B : Set M) := rfl
theorem coe_pow (A : MonoidLang M) (n : ℕ) :
    ((A ^ n : MonoidLang M) : Set M) = npowSet n A.set := rfl
theorem coe_kstar (A : MonoidLang M) :
    ((A∗ : MonoidLang M) : Set M) = ⋃ n : ℕ, npowSet n A.set := rfl

@[simp] theorem notMem_zero (m : M) : m ∉ (0 : MonoidLang M) := id
@[simp] theorem mem_one {m : M} : m ∈ (1 : MonoidLang M) ↔ m = 1 := Set.mem_singleton_iff
@[simp] theorem mem_add {A B : MonoidLang M} {m : M} : m ∈ A + B ↔ m ∈ A ∨ m ∈ B := Iff.rfl
theorem mem_mul {A B : MonoidLang M} {m : M} :
    m ∈ A * B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = m := Set.mem_image2
theorem mem_pow {A : MonoidLang M} {n : ℕ} {m : M} :
    m ∈ A ^ n ↔ m ∈ npowSet n A.set := Iff.rfl
theorem mem_kstar {A : MonoidLang M} {m : M} :
    m ∈ A∗ ↔ ∃ n : ℕ, m ∈ A ^ n := Set.mem_iUnion

/-- Subset characterization of order on `MonoidLang M`. -/
theorem le_iff_subset {A B : MonoidLang M} : A ≤ B ↔ (A : Set M) ⊆ (B : Set M) :=
  (MonoidLang.ext_iff (x := A + B) (y := B)).trans Set.union_eq_right

private theorem npowSet_succ' (A : Set M) (n : ℕ) :
    npowSet (n + 1) A = Set.image2 (· * ·) A (npowSet n A) :=
  congrArg MonoidLang.set (pow_succ' (⟨A⟩ : MonoidLang M) n)

/-- `MonoidLang M` is a left-biased pre-Kleene algebra. -/
instance instPreKleeneAlgebra : PreKleeneAlgebra (MonoidLang M) where
  one_add_mul_kstar A := by
    apply MonoidLang.ext
    ext m
    change m ∈ ((1 + A * A∗ : MonoidLang M) : Set M) ↔ m ∈ ((A∗ : MonoidLang M) : Set M)
    rw [coe_add, coe_one, coe_mul, coe_kstar]
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image2, Set.mem_iUnion]
    constructor
    · rintro (rfl | ⟨a, ha, b, ⟨n, hb⟩, rfl⟩)
      · exact ⟨0, rfl⟩
      · refine ⟨n + 1, ?_⟩; rw [npowSet_succ']; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨_ | n, hm⟩
      · left; exact hm
      · right; rw [npowSet_succ'] at hm
        obtain ⟨a, ha, b, hb, rfl⟩ := hm; exact ⟨a, ha, b, ⟨n, hb⟩, rfl⟩

/-- `MonoidLang M` is a star-continuous Kleene algebra. -/
instance instIsStarContinuous : IsStarContinuousKleeneAlgebra (MonoidLang M) where
  isLUB_mul_pow_mul P Q R := by
    refine ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ mul_pow_mul_le_preKstar P Q R n, fun B hB ↦ ?_⟩
    rw [le_iff_subset]; intro x hx
    obtain ⟨pq, hpq, r, hr, rfl⟩ := mem_mul.mp hx
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_mul.mp hpq
    obtain ⟨n, hqn⟩ := mem_kstar.mp hq
    exact le_iff_subset.mp (hB ⟨n, rfl⟩)
      (mem_mul.mpr ⟨p * q, mem_mul.mpr ⟨p, hp, q, hqn, rfl⟩, r, hr, rfl⟩)

/-- `MonoidLang M` is a Kleene algebra. -/
instance instKleeneAlgebra : KleeneAlgebra (MonoidLang M) :=
  kleeneAlgebraOfIsStarContinuous

end MonoidLang

/-- Inductive predicate characterizing regular subsets of a monoid `M` (`ℒ'M`). -/
inductive IsRegularMonoidLang {M : Type u} [Monoid M] : MonoidLang M → Prop
  | zero : IsRegularMonoidLang 0
  | one : IsRegularMonoidLang 1
  | singleton (m : M) : IsRegularMonoidLang ⟨{m}⟩
  | add {A B} : IsRegularMonoidLang A → IsRegularMonoidLang B → IsRegularMonoidLang (A + B)
  | mul {A B} : IsRegularMonoidLang A → IsRegularMonoidLang B → IsRegularMonoidLang (A * B)
  | kstar {A} : IsRegularMonoidLang A → IsRegularMonoidLang (A∗)

/-- Closure of `IsRegularMonoidLang` under natural powers. -/
theorem IsRegularMonoidLang.pow {M : Type u} [Monoid M] {A : MonoidLang M}
    (hA : IsRegularMonoidLang A) : ∀ n : ℕ, IsRegularMonoidLang (A ^ n)
  | 0 => by rw [pow_zero]; exact .one
  | n + 1 => by rw [pow_succ]; exact .mul (hA.pow n) hA

/-- Algebra `ℒ'M` of regular languages over a monoid `M`. -/
@[ext]
structure RegMonoidLang (M : Type u) [Monoid M] : Type u where
  /-- Underlying monoid language in `MonoidLang M`. -/
  toMonoidLang : MonoidLang M
  /-- Proof of regularity. -/
  isRegular : IsRegularMonoidLang toMonoidLang

namespace RegMonoidLang

variable {M : Type u} [Monoid M]

/-- `SetLike` instance on `RegMonoidLang M` viewing a regular language as a `Set M`. -/
instance instSetLike : SetLike (RegMonoidLang M) M where
  coe L := L.toMonoidLang.set
  coe_injective A B h := by cases A; cases B; congr; exact MonoidLang.ext h

/-- Semiring structure on `RegMonoidLang M`. -/
instance instSemiring : Semiring (RegMonoidLang M) where
  zero := ⟨0, .zero⟩
  one := ⟨1, .one⟩
  add A B := ⟨A.1 + B.1, .add A.2 B.2⟩
  mul A B := ⟨A.1 * B.1, .mul A.2 B.2⟩
  nsmul n A := match n with | 0 => ⟨0, .zero⟩ | _ + 1 => A
  nsmul_zero _ := rfl
  nsmul_succ n A := by
    cases n with
    | zero => exact RegMonoidLang.ext (zero_add A.1).symm
    | succ _ => exact RegMonoidLang.ext (add_idem A.1).symm
  npow n A := ⟨A.1 ^ n, A.2.pow n⟩
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast n := if n = 0 then ⟨0, .zero⟩ else ⟨1, .one⟩
  natCast_zero := rfl
  natCast_succ n := by
    cases n with
    | zero => exact RegMonoidLang.ext (zero_add (1 : MonoidLang M)).symm
    | succ _ => exact RegMonoidLang.ext (add_idem (1 : MonoidLang M)).symm
  add_assoc A B C := RegMonoidLang.ext (add_assoc A.1 B.1 C.1)
  zero_add A := RegMonoidLang.ext (zero_add A.1)
  add_zero A := RegMonoidLang.ext (add_zero A.1)
  add_comm A B := RegMonoidLang.ext (add_comm A.1 B.1)
  mul_assoc A B C := RegMonoidLang.ext (mul_assoc A.1 B.1 C.1)
  zero_mul A := RegMonoidLang.ext (zero_mul A.1)
  mul_zero A := RegMonoidLang.ext (mul_zero A.1)
  one_mul A := RegMonoidLang.ext (one_mul A.1)
  mul_one A := RegMonoidLang.ext (mul_one A.1)
  left_distrib A B C := RegMonoidLang.ext (mul_add A.1 B.1 C.1)
  right_distrib A B C := RegMonoidLang.ext (add_mul A.1 B.1 C.1)

/-- Idempotent semiring structure on `RegMonoidLang M`. -/
instance instIdemSemiring : IdemSemiring (RegMonoidLang M) :=
  IdemSemiring.ofSemiring fun A ↦ RegMonoidLang.ext (add_idem A.1)

/-- Kleene star on `RegMonoidLang M`. -/
instance instKStar : KStar (RegMonoidLang M) where
  kstar A := ⟨A.1∗, .kstar A.2⟩

/-- `RegMonoidLang M` is a pre-Kleene algebra. -/
instance instPreKleeneAlgebra : PreKleeneAlgebra (RegMonoidLang M) where
  one_add_mul_kstar A := RegMonoidLang.ext (one_add_mul_preKstar A.1)

/-- Subset characterization of order on `RegMonoidLang M`. -/
theorem le_iff_subset {A B : RegMonoidLang M} : A ≤ B ↔ (A : Set M) ⊆ (B : Set M) :=
  (RegMonoidLang.ext_iff (x := A + B) (y := B)).trans MonoidLang.le_iff_subset

/-- `RegMonoidLang M` is a star-continuous Kleene algebra. -/
instance instIsStarContinuous : IsStarContinuousKleeneAlgebra (RegMonoidLang M) where
  isLUB_mul_pow_mul P Q R := by
    refine ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ mul_pow_mul_le_preKstar P Q R n, fun B hB ↦ ?_⟩
    rw [le_iff_subset]
    have hB' : B.1 ∈ upperBounds (Set.range fun n : ℕ ↦ P.1 * Q.1 ^ n * R.1) := by
      rintro _ ⟨n, rfl⟩; exact MonoidLang.le_iff_subset.mpr (le_iff_subset.mp (hB ⟨n, rfl⟩))
    exact MonoidLang.le_iff_subset.mp
      ((IsStarContinuousKleeneAlgebra.isLUB_mul_pow_mul P.1 Q.1 R.1).2 hB')

/-- `RegMonoidLang M` is a Kleene algebra. -/
instance instKleeneAlgebra : KleeneAlgebra (RegMonoidLang M) :=
  kleeneAlgebraOfIsStarContinuous

@[simp] theorem coe_zero : ((0 : RegMonoidLang M) : Set M) = ∅ := rfl
@[simp] theorem coe_one : ((1 : RegMonoidLang M) : Set M) = {1} := rfl
@[simp] theorem coe_add (A B : RegMonoidLang M) :
    ((A + B : RegMonoidLang M) : Set M) = (A : Set M) ∪ (B : Set M) := rfl
theorem coe_mul (A B : RegMonoidLang M) :
    ((A * B : RegMonoidLang M) : Set M) = Set.image2 (· * ·) (A : Set M) (B : Set M) := rfl
theorem coe_pow (A : RegMonoidLang M) (n : ℕ) :
    ((A ^ n : RegMonoidLang M) : Set M) = MonoidLang.npowSet n (A : Set M) := rfl
theorem coe_kstar (A : RegMonoidLang M) :
    ((A∗ : RegMonoidLang M) : Set M) = ⋃ n : ℕ, ((A ^ n : RegMonoidLang M) : Set M) := rfl

@[simp] theorem notMem_zero (m : M) : m ∉ (0 : RegMonoidLang M) := id
@[simp] theorem mem_one {m : M} : m ∈ (1 : RegMonoidLang M) ↔ m = 1 := Set.mem_singleton_iff
@[simp] theorem mem_add {A B : RegMonoidLang M} {m : M} : m ∈ A + B ↔ m ∈ A ∨ m ∈ B := Iff.rfl
theorem mem_mul {A B : RegMonoidLang M} {m : M} :
    m ∈ A * B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = m := Set.mem_image2
theorem mem_pow {A : RegMonoidLang M} {n : ℕ} {m : M} :
    m ∈ A ^ n ↔ m ∈ MonoidLang.npowSet n (A : Set M) := Iff.rfl
theorem mem_kstar {A : RegMonoidLang M} {m : M} :
    m ∈ A∗ ↔ ∃ n : ℕ, m ∈ A ^ n := Set.mem_iUnion

/-- Singleton regular language `{m}` as a monoid homomorphism `M →* RegMonoidLang M`. -/
@[expose] def ofMonoid : M →* RegMonoidLang M where
  toFun m := ⟨⟨{m}⟩, .singleton m⟩
  map_one' := rfl
  map_mul' _ _ := RegMonoidLang.ext (MonoidLang.ext Set.image2_singleton.symm)

@[simp] theorem coe_ofMonoid (m : M) : ((ofMonoid m : RegMonoidLang M) : Set M) = {m} := rfl
@[simp] theorem mem_ofMonoid {m x : M} : x ∈ ofMonoid m ↔ x = m := Set.mem_singleton_iff

/-- `RegMonoidLang.ofMonoid` (`m ↦ {m}`) is injective. -/
theorem ofMonoid_injective : Function.Injective (ofMonoid (M := M)) :=
  fun _ _ h ↦ Set.singleton_injective (congrArg SetLike.coe h)

private theorem image_npowSet {N : Type v} [Monoid N] (f : M →* N) (S : Set M) :
    ∀ n : ℕ, f '' MonoidLang.npowSet n S = MonoidLang.npowSet n (f '' S)
  | 0 => by simp [MonoidLang.npowSet]
  | n + 1 => by
      simp only [MonoidLang.npowSet, ← image_npowSet f S n]
      exact Set.image_image2_distrib (map_mul f)

/-- Regularity is preserved under direct image along a monoid homomorphism. -/
theorem isRegular_image {N : Type v} [Monoid N] (f : M →* N) {A : MonoidLang M}
    (hA : IsRegularMonoidLang A) : IsRegularMonoidLang ⟨f '' A.set⟩ := by
  induction hA with
  | zero =>
      change IsRegularMonoidLang ⟨f '' ((0 : MonoidLang M) : Set M)⟩
      rw [MonoidLang.coe_zero, Set.image_empty]; exact .zero
  | one =>
      change IsRegularMonoidLang ⟨f '' ((1 : MonoidLang M) : Set M)⟩
      rw [MonoidLang.coe_one, Set.image_singleton, map_one]; exact .one
  | singleton m =>
      change IsRegularMonoidLang ⟨f '' {m}⟩; rw [Set.image_singleton]; exact .singleton (f m)
  | add _ _ ihA ihB =>
      change IsRegularMonoidLang ⟨f '' (_ ∪ _)⟩; rw [Set.image_union]; exact .add ihA ihB
  | mul _ _ ihA ihB =>
      change IsRegularMonoidLang ⟨f '' Set.image2 (· * ·) _ _⟩
      rw [Set.image_image2_distrib (map_mul f)]; exact .mul ihA ihB
  | kstar _ ihA =>
      change IsRegularMonoidLang ⟨f '' ⋃ n : ℕ, MonoidLang.npowSet n _⟩
      rw [Set.image_iUnion]; simp_rw [image_npowSet f]; exact .kstar ihA

/-- Functorial pushforward of regular monoid languages along a monoid homomorphism `f : M →* N`.
-/
@[expose]
def map {N : Type v} [Monoid N] (f : M →* N) : RegMonoidLang M →ₚₖ RegMonoidLang N where
  toFun L := ⟨⟨f '' (L : Set M)⟩, isRegular_image f L.2⟩
  map_one' := SetLike.ext' <| by
    change f '' ((1 : RegMonoidLang M) : Set M) = ((1 : RegMonoidLang N) : Set N)
    rw [coe_one, coe_one, Set.image_singleton, map_one]
  map_mul' a b := SetLike.ext' <| by
    change f '' ((a * b : RegMonoidLang M) : Set M) =
      ((⟨⟨f '' (a : Set M)⟩, isRegular_image f a.2⟩ *
        ⟨⟨f '' (b : Set M)⟩, isRegular_image f b.2⟩ : RegMonoidLang N) : Set N)
    rw [coe_mul, coe_mul, Set.image_image2_distrib (map_mul f)]
    rfl
  map_zero' := SetLike.ext' <| by
    change f '' ((0 : RegMonoidLang M) : Set M) = ((0 : RegMonoidLang N) : Set N)
    rw [coe_zero, coe_zero, Set.image_empty]
  map_add' a b := SetLike.ext' <| by
    change f '' ((a + b : RegMonoidLang M) : Set M) =
      ((⟨⟨f '' (a : Set M)⟩, isRegular_image f a.2⟩ +
        ⟨⟨f '' (b : Set M)⟩, isRegular_image f b.2⟩ : RegMonoidLang N) : Set N)
    rw [coe_add, coe_add, Set.image_union]
    rfl
  map_kstar' a := SetLike.ext' <| by
    let b : RegMonoidLang N := ⟨⟨f '' (a : Set M)⟩, isRegular_image f a.2⟩
    change f '' ((a∗ : RegMonoidLang M) : Set M) = ((b∗ : RegMonoidLang N) : Set N)
    rw [coe_kstar, coe_kstar]
    simp_rw [coe_pow, Set.image_iUnion, image_npowSet f]
    rfl

@[simp] theorem coe_map {N : Type v} [Monoid N] (f : M →* N) (L : RegMonoidLang M) :
    ((map f L : RegMonoidLang N) : Set N) = f '' (L : Set M) := rfl

@[simp] theorem map_ofMonoid {N : Type v} [Monoid N] (f : M →* N) (m : M) :
    map f (ofMonoid m) = ofMonoid (f m) := SetLike.ext' Set.image_singleton

@[simp] theorem map_id : map (MonoidHom.id M) = PreKleeneHom.id (RegMonoidLang M) := by
  refine DFunLike.ext _ _ fun L ↦ SetLike.ext' ?_
  rw [coe_map, PreKleeneHom.id_apply, MonoidHom.coe_id, Set.image_id]

/-- Composition law for `RegMonoidLang.map`. -/
theorem map_comp {N : Type v} {P : Type w} [Monoid N] [Monoid P] (g : N →* P) (f : M →* N) :
    map (g.comp f) = (map g).comp (map f) := by
  refine DFunLike.ext _ _ fun L ↦ SetLike.ext' ?_
  rw [PreKleeneHom.comp_apply, coe_map, coe_map, coe_map, MonoidHom.coe_comp, Set.image_comp]

/-- Structural induction on `RegMonoidLang M` matching its regular constructors. -/
@[elab_as_elim]
theorem induction_on {P : RegMonoidLang M → Prop} (L : RegMonoidLang M)
    (h0 : P 0) (h1 : P 1) (hs : ∀ m : M, P (ofMonoid m))
    (hadd : ∀ {A B}, P A → P B → P (A + B))
    (hmul : ∀ {A B}, P A → P B → P (A * B))
    (hstar : ∀ {A}, P A → P (A∗)) : P L := by
  rcases L with ⟨S, hS⟩
  induction hS with
  | zero => exact h0
  | one => exact h1
  | singleton m => exact hs m
  | add _ _ ihA ihB => exact hadd ihA ihB
  | mul _ _ ihA ihB => exact hmul ihA ihB
  | kstar _ ihA => exact hstar ihA

end RegMonoidLang

/-- Star-continuous Kleene algebra `ℒX` of regular trace languages over a commutable set `X`. -/
abbrev RegLang (X : CommSet.{u}) : Type u := RegMonoidLang (TraceMonoid X)

/-- Canonical singleton trace embedding `TraceMonoid X →* RegLang X`. -/
@[expose]
def RegLang.ofS {X : CommSet.{u}} : TraceMonoid X →* RegLang X := RegMonoidLang.ofMonoid

/-- Canonical symbol embedding `X → RegLang X` sending `x ↦ {x}`. -/
@[expose]
def RegLang.of {X : CommSet.{u}} (x : X) : RegLang X := RegLang.ofS (TraceMonoid.of x)

/-- Canonical symbol embedding `CommHom X (monoidToCommSet (RegLang X))`. -/
def RegLang.ofHom {X : CommSet.{u}} : CommHom X (monoidToCommSet (RegLang X)) :=
  (CommHom.ofMonoidHom RegLang.ofS).comp TraceMonoid.ofHom

@[simp] theorem RegLang.ofHom_apply {X : CommSet.{u}} (x : X) : RegLang.ofHom x = RegLang.of x := by
  have h1 : (CommHom.ofMonoidHom (RegLang.ofS (X := X))).comp TraceMonoid.ofHom x =
      CommHom.ofMonoidHom (RegLang.ofS (X := X)) (TraceMonoid.ofHom x) :=
    CommHom.comp_apply _ _ x
  have h2 : CommHom.ofMonoidHom (RegLang.ofS (X := X)) (TraceMonoid.ofHom x) =
      RegLang.ofS (TraceMonoid.ofHom x) :=
    CommHom.ofMonoidHom_apply (M := TraceMonoid X) (N := RegLang X) RegLang.ofS _
  have h3 : RegLang.ofS (TraceMonoid.ofHom x) = RegLang.of x :=
    congrArg RegLang.ofS (TraceMonoid.ofHom_apply x)
  exact h1.trans (h2.trans h3)

@[simp] theorem RegLang.coe_ofS {X : CommSet.{u}} (s : TraceMonoid X) :
    ((RegLang.ofS s : RegLang X) : Set (TraceMonoid X)) = {s} := rfl

@[simp] theorem RegLang.coe_of {X : CommSet.{u}} (x : X) :
    ((RegLang.of x : RegLang X) : Set (TraceMonoid X)) = {TraceMonoid.of x} := rfl

@[simp] theorem RegLang.mem_ofS {X : CommSet.{u}} {s t : TraceMonoid X} :
    t ∈ RegLang.ofS s ↔ t = s := Set.mem_singleton_iff

@[simp] theorem RegLang.mem_of {X : CommSet.{u}} {x : X} {t : TraceMonoid X} :
    t ∈ RegLang.of x ↔ t = TraceMonoid.of x := Set.mem_singleton_iff

/-- Language interpretation `l : FreePreKA X →ₚₖ RegLang X` mapping `x ↦ {x}`. -/
def langHom {X : CommSet.{u}} : FreePreKA X →ₚₖ RegLang X := FreePreKA.lift RegLang.ofHom

/-- Language interpretation `FreeKA X →ₚₖ RegLang X` factored through `FreeKA X`. -/
def freeKAToRegLang {X : CommSet.{u}} : FreeKA X →ₚₖ RegLang X := FreeKA.lift RegLang.ofHom

@[simp] theorem freeKAToRegLang_comp_toFreeKA {X : CommSet.{u}} :
    (@freeKAToRegLang X).comp FreePreKA.toFreeKA = langHom :=
  FreePreKA.hom_ext fun x ↦ by
    rw [PreKleeneHom.comp_apply, FreePreKA.toFreeKA_of]
    change FreeKA.lift RegLang.ofHom (FreeKA.of x) = langHom (FreePreKA.of x)
    rw [FreeKA.lift_of]
    exact (FreePreKA.lift_of RegLang.ofHom x).symm

@[simp] theorem langHom_of {X : CommSet.{u}} (x : X) :
    langHom (FreePreKA.of x) = RegLang.of x := by
  change FreePreKA.lift RegLang.ofHom (FreePreKA.of x) = RegLang.of x
  rw [FreePreKA.lift_of, RegLang.ofHom_apply]

@[simp] theorem langHom_ofS {X : CommSet.{u}} (s : TraceMonoid X) :
    langHom (FreePreKA.ofS s) = RegLang.ofS s := by
  have h : (langHom (X := X)).toMonoidHom.comp FreePreKA.ofS = RegLang.ofS := by
    refine TraceMonoid.hom_ext fun x ↦ ?_
    change langHom (FreePreKA.ofS (TraceMonoid.of x)) = RegLang.ofS (TraceMonoid.of x)
    rw [FreePreKA.ofS_of, langHom_of]
    rfl
  exact DFunLike.congr_fun h s

theorem coe_langHom_ofS {X : CommSet.{u}} (s : TraceMonoid X) :
    ((langHom (FreePreKA.ofS s) : RegLang X) : Set (TraceMonoid X)) = {s} := by
  rw [langHom_ofS, RegLang.coe_ofS]

theorem coe_langHom_of {X : CommSet.{u}} (x : X) :
    ((langHom (FreePreKA.of x) : RegLang X) : Set (TraceMonoid X)) = {TraceMonoid.of x} := by
  rw [langHom_of, RegLang.coe_of]

@[simp] theorem freeKAToRegLang_ofS {X : CommSet.{u}} (s : TraceMonoid X) :
    freeKAToRegLang (FreeKA.ofS s) = RegLang.ofS s := by
  have hc := DFunLike.congr_fun (freeKAToRegLang_comp_toFreeKA (X := X)) (FreePreKA.ofS s)
  rw [PreKleeneHom.comp_apply, FreePreKA.toFreeKA_ofS, langHom_ofS] at hc
  exact hc

@[simp] theorem langHom_map {X : CommSet.{u}} {Y : CommSet.{v}}
    (f : CommHom X Y) (e : FreePreKA X) :
    langHom (FreePreKA.map f e) = RegMonoidLang.map (TraceMonoid.map f) (langHom e) := by
  have h : (langHom (X := Y)).comp (FreePreKA.map f) =
      (RegMonoidLang.map (TraceMonoid.map f)).comp langHom :=
    FreePreKA.hom_ext fun x ↦ by
      rw [PreKleeneHom.comp_apply, PreKleeneHom.comp_apply, FreePreKA.map_of, langHom_of,
        langHom_of]
      refine SetLike.ext' ?_
      change ((RegLang.of (f x) : RegLang Y) : Set (TraceMonoid Y)) =
        ((RegMonoidLang.map (TraceMonoid.map f) (RegLang.of x) : RegLang Y) : Set (TraceMonoid Y))
      rw [RegLang.coe_of, RegMonoidLang.coe_map, RegLang.coe_of, Set.image_singleton,
        TraceMonoid.map_of]
  exact (PreKleeneHom.comp_apply (langHom (X := Y)) (FreePreKA.map f) e).symm.trans
    ((DFunLike.congr_fun h e).trans
      (PreKleeneHom.comp_apply (RegMonoidLang.map (TraceMonoid.map f)) langHom e))

/-- Surjectivity of `langHom : FreePreKA X →ₚₖ RegLang X`. -/
theorem langHom_surjective {X : CommSet.{u}} : Function.Surjective (@langHom X) := by
  rintro ⟨S, hS⟩
  induction hS with
  | zero => exact ⟨0, map_zero langHom⟩
  | one => exact ⟨1, map_one langHom⟩
  | singleton s => exact ⟨FreePreKA.ofS s, langHom_ofS s⟩
  | add _ _ ihA ihB =>
      obtain ⟨e₁, he₁⟩ := ihA
      obtain ⟨e₂, he₂⟩ := ihB
      exact ⟨e₁ + e₂, by rw [map_add, he₁, he₂]; rfl⟩
  | mul _ _ ihA ihB =>
      obtain ⟨e₁, he₁⟩ := ihA
      obtain ⟨e₂, he₂⟩ := ihB
      exact ⟨e₁ * e₂, by rw [map_mul, he₁, he₂]; rfl⟩
  | kstar _ ihA =>
      obtain ⟨e, he⟩ := ihA
      exact ⟨e∗, by rw [langHom.map_kstar, he]; rfl⟩

private theorem starCont_context_le_of_reg {X : CommSet.{u}} {Y : Type v}
    [PreKleeneAlgebra Y] [IsStarContinuousKleeneAlgebra Y] (f : FreePreKA X →ₚₖ Y)
    (r : RegularExpression X) :
    ∀ (a b c : Y),
      (∀ s ∈ langHom (FreePreKA.mk r), a * f (FreePreKA.ofS s) * b ≤ c) →
        a * f (FreePreKA.mk r) * b ≤ c := by
  induction r with
  | zero =>
      intro a b c _
      change a * f (FreePreKA.mk 0) * b ≤ c
      rw [FreePreKA.mk_zero, map_zero, mul_zero, zero_mul]
      exact zero_le
  | epsilon =>
      intro a b c hc
      have h1 : (1 : TraceMonoid X) ∈ langHom (FreePreKA.mk 1) := by
        rw [FreePreKA.mk_one, map_one]; exact RegMonoidLang.mem_one.mpr rfl
      simpa [FreePreKA.mk_one] using hc 1 h1
  | char x =>
      intro a b c hc
      have hx : TraceMonoid.of x ∈ langHom (FreePreKA.mk (.char x)) := by
        rw [FreePreKA.mk_char, langHom_of]; exact RegLang.mem_of.mpr rfl
      simpa [FreePreKA.mk_char, FreePreKA.ofS_of] using hc (TraceMonoid.of x) hx
  | plus p q ihp ihq =>
      intro a b c hc
      change a * f (FreePreKA.mk (p + q)) * b ≤ c
      rw [FreePreKA.mk_add, map_add, mul_add, add_mul]
      refine add_le_iff.mpr ⟨?_, ?_⟩
      · exact ihp a b c fun s hs ↦ hc s <| by
          change s ∈ langHom (FreePreKA.mk (p + q))
          rw [FreePreKA.mk_add, map_add, RegMonoidLang.mem_add]; exact Or.inl hs
      · exact ihq a b c fun s hs ↦ hc s <| by
          change s ∈ langHom (FreePreKA.mk (p + q))
          rw [FreePreKA.mk_add, map_add, RegMonoidLang.mem_add]; exact Or.inr hs
  | comp p q ihp ihq =>
      intro a b c hc
      change a * f (FreePreKA.mk (p * q)) * b ≤ c
      rw [FreePreKA.mk_mul, map_mul, ← mul_assoc a (f (FreePreKA.mk p)) (f (FreePreKA.mk q)),
        mul_assoc (a * f (FreePreKA.mk p)) (f (FreePreKA.mk q)) b]
      refine ihp a (f (FreePreKA.mk q) * b) c fun s₁ hs₁ ↦ ?_
      rw [← mul_assoc (a * f (FreePreKA.ofS s₁)) (f (FreePreKA.mk q)) b]
      refine ihq (a * f (FreePreKA.ofS s₁)) b c fun s₂ hs₂ ↦ ?_
      have hmul : a * f (FreePreKA.ofS s₁) * f (FreePreKA.ofS s₂) * b =
          a * f (FreePreKA.ofS (s₁ * s₂)) * b := by
        simp only [map_mul, mul_assoc]
      rw [hmul]
      exact hc (s₁ * s₂) <| by
        change s₁ * s₂ ∈ langHom (FreePreKA.mk (p * q))
        rw [FreePreKA.mk_mul, map_mul, RegMonoidLang.mem_mul]
        exact ⟨s₁, hs₁, s₂, hs₂, rfl⟩
  | star p ihp =>
      intro a b c hc
      rw [FreePreKA.mk_star, f.map_kstar, mul_preKstar_mul_le_iff]
      intro n
      have hpow : ∀ (n : ℕ) (a' b' : Y),
          (∀ s ∈ (langHom (FreePreKA.mk p) : RegLang X) ^ n, a' * f (FreePreKA.ofS s) * b' ≤ c) →
            a' * (f (FreePreKA.mk p)) ^ n * b' ≤ c := by
        intro m
        induction m with
        | zero =>
            intro a' b' hc'
            simpa using hc' 1 (by rw [pow_zero]; exact RegMonoidLang.mem_one.mpr rfl)
        | succ m ihm =>
            intro a' b' hc'
            rw [pow_succ, ← mul_assoc a' (f (FreePreKA.mk p) ^ m) (f (FreePreKA.mk p)),
              mul_assoc (a' * f (FreePreKA.mk p) ^ m) (f (FreePreKA.mk p)) b']
            refine ihm a' (f (FreePreKA.mk p) * b') fun s₁ hs₁ ↦ ?_
            rw [← mul_assoc (a' * f (FreePreKA.ofS s₁)) (f (FreePreKA.mk p)) b']
            refine ihp (a' * f (FreePreKA.ofS s₁)) b' c fun s₂ hs₂ ↦ ?_
            have hmul : a' * f (FreePreKA.ofS s₁) * f (FreePreKA.ofS s₂) * b' =
                a' * f (FreePreKA.ofS (s₁ * s₂)) * b' := by
              simp only [map_mul, mul_assoc]
            rw [hmul]
            exact hc' (s₁ * s₂) <| by
              rw [pow_succ, RegMonoidLang.mem_mul]; exact ⟨s₁, hs₁, s₂, hs₂, rfl⟩
      refine hpow n a b fun s hs ↦ hc s ?_
      rw [FreePreKA.mk_star, langHom.map_kstar, RegMonoidLang.mem_kstar]
      exact ⟨n, hs⟩

private theorem ofS_le_of_mem_langHom_reg_aux {X : CommSet.{u}} (s : TraceMonoid X)
    (r : RegularExpression X) (hs : s ∈ langHom (FreePreKA.mk r)) :
    FreePreKA.ofS s ≤ FreePreKA.mk r := by
  induction r generalizing s with
  | zero => simp at hs
  | epsilon =>
      change s ∈ langHom (FreePreKA.mk 1) at hs
      rw [FreePreKA.mk_one, map_one, RegMonoidLang.mem_one] at hs
      change FreePreKA.ofS s ≤ FreePreKA.mk 1
      rw [hs, FreePreKA.mk_one, map_one]
  | char x =>
      rw [FreePreKA.mk_char, langHom_of, RegLang.mem_of] at hs
      rw [hs, FreePreKA.ofS_of, FreePreKA.mk_char]
  | plus r₁ r₂ ih₁ ih₂ =>
      change s ∈ langHom (FreePreKA.mk (r₁ + r₂)) at hs
      rw [FreePreKA.mk_add, map_add, RegMonoidLang.mem_add] at hs
      change FreePreKA.ofS s ≤ FreePreKA.mk (r₁ + r₂)
      rw [FreePreKA.mk_add]
      rcases hs with hs₁ | hs₂
      · exact (ih₁ s hs₁).trans le_sup_left
      · exact (ih₂ s hs₂).trans le_sup_right
  | comp r₁ r₂ ih₁ ih₂ =>
      change s ∈ langHom (FreePreKA.mk (r₁ * r₂)) at hs
      rw [FreePreKA.mk_mul, map_mul, RegMonoidLang.mem_mul] at hs
      obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hs
      change FreePreKA.ofS (s₁ * s₂) ≤ FreePreKA.mk (r₁ * r₂)
      rw [FreePreKA.mk_mul, map_mul]
      exact mul_le_mul' (ih₁ s₁ hs₁) (ih₂ s₂ hs₂)
  | star r ih =>
      rw [FreePreKA.mk_star, langHom.map_kstar, RegMonoidLang.mem_kstar] at hs
      obtain ⟨n, hsn⟩ := hs
      rw [FreePreKA.mk_star]
      have hpow : FreePreKA.ofS s ≤ (FreePreKA.mk r) ^ n := by
        induction n generalizing s with
        | zero =>
            rw [pow_zero] at hsn ⊢
            exact (RegMonoidLang.mem_one.mp hsn) ▸ (map_one FreePreKA.ofS).le
        | succ n ihn =>
            rw [pow_succ, RegMonoidLang.mem_mul] at hsn
            obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := hsn
            rw [map_mul, pow_succ]
            exact mul_le_mul' (ihn s₁ hs₁) (ih s₂ hs₂)
      exact hpow.trans (pow_le_preKstar (FreePreKA.mk r) n)

/-- Every morphism `f : FreePreKA X →ₚₖ Y` into a star-continuous Kleene algebra `Y` factors
uniquely through `langHom : FreePreKA X →ₚₖ RegLang X`. -/
theorem exists_unique_factor_through_langHom {X : CommSet.{u}} {Y : Type v}
    [PreKleeneAlgebra Y] [IsStarContinuousKleeneAlgebra Y] (f : FreePreKA X →ₚₖ Y) :
    ∃! g : RegLang X →ₚₖ Y, g.comp langHom = f := by
  have hle : ∀ e₁ e₂ : FreePreKA X, langHom e₁ ≤ langHom e₂ → f e₁ ≤ f e₂ := by
    intro e₁ e₂ h12
    obtain ⟨r, rfl⟩ := FreePreKA.mk_surjective e₁
    simpa using starCont_context_le_of_reg f r 1 1 (f e₂) fun s hs ↦ by
      have hs₂ : s ∈ langHom e₂ := RegMonoidLang.le_iff_subset.mp h12 hs
      obtain ⟨r₂, rfl⟩ := FreePreKA.mk_surjective e₂
      simpa using f.mono (ofS_le_of_mem_langHom_reg_aux s r₂ hs₂)
  have hcompat : ∀ e₁ e₂ : FreePreKA X, langHom e₁ = langHom e₂ → f e₁ = f e₂ :=
    fun e₁ e₂ h ↦ le_antisymm (hle e₁ e₂ h.le) (hle e₂ e₁ h.symm.le)
  let liftFn (L : RegLang X) : Y := f (langHom_surjective L).choose
  have hspec (e : FreePreKA X) : liftFn (langHom e) = f e :=
    hcompat _ _ (langHom_surjective (langHom e)).choose_spec
  let g : RegLang X →ₚₖ Y :=
    { toFun := liftFn
      map_one' := by rw [← map_one langHom, hspec, map_one]
      map_mul' := fun A B ↦ by
        obtain ⟨a, rfl⟩ := langHom_surjective A
        obtain ⟨b, rfl⟩ := langHom_surjective B
        rw [← map_mul, hspec, hspec, hspec, map_mul]
      map_zero' := by rw [← map_zero langHom, hspec, map_zero]
      map_add' := fun A B ↦ by
        obtain ⟨a, rfl⟩ := langHom_surjective A
        obtain ⟨b, rfl⟩ := langHom_surjective B
        rw [← map_add, hspec, hspec, hspec, map_add]
      map_kstar' := fun A ↦ by
        obtain ⟨a, rfl⟩ := langHom_surjective A
        rw [← langHom.map_kstar, hspec, hspec, f.map_kstar] }
  refine ⟨g, FreePreKA.hom_ext fun x ↦ ?_, fun g' hg' ↦ ?_⟩
  · rw [PreKleeneHom.comp_apply]; exact hspec (FreePreKA.of x)
  · ext L
    obtain ⟨e, rfl⟩ := langHom_surjective L
    calc
      g' (langHom e) = g'.comp langHom e := (PreKleeneHom.comp_apply g' langHom e).symm
      _ = f e := DFunLike.congr_fun hg' e
      _ = g (langHom e) := (hspec e).symm

/-! ### Canonical Embeddings and Subset Injectivity (`rem:embeddings`) -/

/-- `RegLang.ofS : TraceMonoid X →* RegLang X` is injective. -/
theorem RegLang.ofS_injective {X : CommSet.{u}} : Function.Injective (@RegLang.ofS X) :=
  RegMonoidLang.ofMonoid_injective

/-- `FreePreKA.ofS : TraceMonoid X →* FreePreKA X` is injective. -/
theorem FreePreKA.ofS_injective {X : CommSet.{u}} : Function.Injective (@FreePreKA.ofS X) :=
  fun _ _ h ↦ RegLang.ofS_injective (by rw [← langHom_ofS, ← langHom_ofS, h])

/-- `FreeKA.ofS : TraceMonoid X →* FreeKA X` is injective. -/
theorem FreeKA.ofS_injective {X : CommSet.{u}} : Function.Injective (@FreeKA.ofS X) :=
  fun _ _ h ↦ RegLang.ofS_injective (by rw [← freeKAToRegLang_ofS, ← freeKAToRegLang_ofS, h])

/-- `FreePreKA.of : X → FreePreKA X` is injective. -/
theorem FreePreKA.of_injective {X : CommSet.{u}} : Function.Injective (@FreePreKA.of X) :=
  fun x y h ↦ TraceMonoid.of_injective <| FreePreKA.ofS_injective <| by
    rw [FreePreKA.ofS_of, FreePreKA.ofS_of, h]

/-- `FreeKA.of : X → FreeKA X` is injective. -/
theorem FreeKA.of_injective {X : CommSet.{u}} : Function.Injective (@FreeKA.of X) :=
  fun x y h ↦ TraceMonoid.of_injective <| FreeKA.ofS_injective <| by
    rw [FreeKA.ofS_of, FreeKA.ofS_of, h]

/-- For any commutable subset `S : Set X`, `FreePreKA (CommSubset X S) →ₚₖ FreePreKA X` is
injective. -/
theorem freePreKA_map_incl_injective (X : CommSet.{u}) (S : Set X) :
    Function.Injective (FreePreKA.map (CommSubset.incl X S)) := by
  let ret := FreePreKA.lift ((CommHom.ofMonoidHom FreePreKA.ofS).comp (projSubset X S))
  have hret : ret.comp (FreePreKA.map (CommSubset.incl X S)) = PreKleeneHom.id _ :=
    FreePreKA.hom_ext fun a ↦ by
      rw [PreKleeneHom.comp_apply, PreKleeneHom.id_apply, FreePreKA.map_of]
      have h1 : ret (FreePreKA.of (CommSubset.incl X S a)) =
          ((CommHom.ofMonoidHom FreePreKA.ofS).comp (projSubset X S)) (CommSubset.incl X S a) :=
        FreePreKA.lift_of _ _
      have h2 : ((CommHom.ofMonoidHom FreePreKA.ofS).comp (projSubset X S))
          (CommSubset.incl X S a) =
          CommHom.ofMonoidHom FreePreKA.ofS (projSubset X S (CommSubset.incl X S a)) :=
        CommHom.comp_apply _ _ _
      have h3 : CommHom.ofMonoidHom FreePreKA.ofS (projSubset X S (CommSubset.incl X S a)) =
          FreePreKA.ofS (projSubset X S (CommSubset.incl X S a)) :=
        CommHom.ofMonoidHom_apply (M := TraceMonoid (CommSubset X S))
          (N := FreePreKA (CommSubset X S)) FreePreKA.ofS _
      exact h1.trans (h2.trans (h3.trans (by rw [projSubset_incl, FreePreKA.ofS_of])))
  exact fun e₁ e₂ he ↦ by
    have h₁ := DFunLike.congr_fun hret e₁
    have h₂ := DFunLike.congr_fun hret e₂
    rw [PreKleeneHom.comp_apply, PreKleeneHom.id_apply] at h₁ h₂
    rw [← h₁, ← h₂, he]

/-- For any commutable subset `S : Set X`, `FreeKA (CommSubset X S) →ₚₖ FreeKA X` is injective. -/
theorem freeKA_map_incl_injective (X : CommSet.{u}) (S : Set X) :
    Function.Injective (FreeKA.map (CommSubset.incl X S)) := by
  let ret := FreeKA.lift ((CommHom.ofMonoidHom FreeKA.ofS).comp (projSubset X S))
  have hret : ret.comp (FreeKA.map (CommSubset.incl X S)) = PreKleeneHom.id _ :=
    FreeKA.hom_ext fun a ↦ by
      rw [PreKleeneHom.comp_apply, PreKleeneHom.id_apply, FreeKA.map_of]
      have h1 : ret (FreeKA.of (CommSubset.incl X S a)) =
          ((CommHom.ofMonoidHom FreeKA.ofS).comp (projSubset X S)) (CommSubset.incl X S a) :=
        FreeKA.lift_of _ _
      have h2 : ((CommHom.ofMonoidHom FreeKA.ofS).comp (projSubset X S))
          (CommSubset.incl X S a) =
          CommHom.ofMonoidHom FreeKA.ofS (projSubset X S (CommSubset.incl X S a)) :=
        CommHom.comp_apply _ _ _
      have h3 : CommHom.ofMonoidHom FreeKA.ofS (projSubset X S (CommSubset.incl X S a)) =
          FreeKA.ofS (projSubset X S (CommSubset.incl X S a)) :=
        CommHom.ofMonoidHom_apply (M := TraceMonoid (CommSubset X S))
          (N := FreeKA (CommSubset X S)) FreeKA.ofS _
      exact h1.trans (h2.trans (h3.trans (by rw [projSubset_incl, FreeKA.ofS_of])))
  exact fun e₁ e₂ he ↦ by
    have h₁ := DFunLike.congr_fun hret e₁
    have h₂ := DFunLike.congr_fun hret e₂
    rw [PreKleeneHom.comp_apply, PreKleeneHom.id_apply] at h₁ h₂
    rw [← h₁, ← h₂, he]

/-- For any commutable subset `S : Set X`, `RegLang (CommSubset X S) →ₚₖ RegLang X` is
injective. -/
theorem regLang_map_incl_injective (X : CommSet.{u}) (S : Set X) :
    Function.Injective (RegMonoidLang.map (TraceMonoid.map (CommSubset.incl X S))) := by
  have hret : ((TraceMonoid.lift (projSubset X S)).comp
      (TraceMonoid.map (CommSubset.incl X S))) = MonoidHom.id _ := by
    refine TraceMonoid.hom_ext fun a ↦ ?_
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, TraceMonoid.map_of, TraceMonoid.lift_of]
    exact projSubset_incl a
  have hmap : (RegMonoidLang.map (TraceMonoid.lift (projSubset X S))).comp
      (RegMonoidLang.map (TraceMonoid.map (CommSubset.incl X S))) = PreKleeneHom.id _ := by
    rw [← RegMonoidLang.map_comp, hret, RegMonoidLang.map_id]
  exact fun L₁ L₂ hL ↦ by
    have h₁ := DFunLike.congr_fun hmap L₁
    have h₂ := DFunLike.congr_fun hmap L₂
    rw [PreKleeneHom.comp_apply, PreKleeneHom.id_apply] at h₁ h₂
    rw [← h₁, ← h₂, hL]

/-! ### Regular-Language Biproduct Operations (`inlL`, `inrL`, `projLeftL`, `projRightL`, `diagL`)
-/

/-- Left regular-language injection `RegLang X →ₚₖ RegLang (X.oplus Y)`. -/
@[expose] def inlL {X : CommSet.{u}} {Y : CommSet.{v}} : RegLang X →ₚₖ RegLang (X.oplus Y) :=
  RegMonoidLang.map inlS

/-- Right regular-language injection `RegLang Y →ₚₖ RegLang (X.oplus Y)`. -/
@[expose] def inrL {X : CommSet.{u}} {Y : CommSet.{v}} : RegLang Y →ₚₖ RegLang (X.oplus Y) :=
  RegMonoidLang.map inrS

/-- Left regular-language projection `RegLang (X.oplus Y) →ₚₖ RegLang X`. -/
@[expose] def projLeftL {X : CommSet.{u}} {Y : CommSet.{v}} :
    RegLang (X.oplus Y) →ₚₖ RegLang X := RegMonoidLang.map projLeftS

/-- Right regular-language projection `RegLang (X.oplus Y) →ₚₖ RegLang Y`. -/
@[expose] def projRightL {X : CommSet.{u}} {Y : CommSet.{v}} :
    RegLang (X.oplus Y) →ₚₖ RegLang Y := RegMonoidLang.map projRightS

/-- Diagonal regular-language morphism `RegLang X →ₚₖ RegLang X.double`. -/
@[expose] def diagL {X : CommSet.{u}} : RegLang X →ₚₖ RegLang X.double :=
  RegMonoidLang.map diagS

@[simp] theorem coe_inlL {X : CommSet.{u}} {Y : CommSet.{v}} (L : RegLang X) :
    ((inlL (Y := Y) L : RegLang (X.oplus Y)) : Set (TraceMonoid (X.oplus Y))) =
      inlS '' (L : Set (TraceMonoid X)) := rfl

@[simp] theorem coe_inrL {X : CommSet.{u}} {Y : CommSet.{v}} (L : RegLang Y) :
    ((inrL (X := X) L : RegLang (X.oplus Y)) : Set (TraceMonoid (X.oplus Y))) =
      inrS '' (L : Set (TraceMonoid Y)) := rfl

@[simp] theorem coe_projLeftL {X : CommSet.{u}} {Y : CommSet.{v}} (L : RegLang (X.oplus Y)) :
    ((projLeftL L : RegLang X) : Set (TraceMonoid X)) =
      projLeftS '' (L : Set (TraceMonoid (X.oplus Y))) := rfl

@[simp] theorem coe_projRightL {X : CommSet.{u}} {Y : CommSet.{v}} (L : RegLang (X.oplus Y)) :
    ((projRightL L : RegLang Y) : Set (TraceMonoid Y)) =
      projRightS '' (L : Set (TraceMonoid (X.oplus Y))) := rfl

@[simp] theorem coe_diagL {X : CommSet.{u}} (L : RegLang X) :
    ((diagL L : RegLang X.double) : Set (TraceMonoid X.double)) =
      diagS '' (L : Set (TraceMonoid X)) := rfl

@[simp] theorem inlL_ofS {X : CommSet.{u}} {Y : CommSet.{v}} (s : TraceMonoid X) :
    (inlL (RegLang.ofS s) : RegLang (X.oplus Y)) = RegLang.ofS (inlS s) :=
  RegMonoidLang.map_ofMonoid inlS s

@[simp] theorem inrL_ofS {X : CommSet.{u}} {Y : CommSet.{v}} (t : TraceMonoid Y) :
    (inrL (RegLang.ofS t) : RegLang (X.oplus Y)) = RegLang.ofS (inrS t) :=
  RegMonoidLang.map_ofMonoid inrS t

@[simp] theorem projLeftL_ofS {X : CommSet.{u}} {Y : CommSet.{v}}
    (s : TraceMonoid (X.oplus Y)) : projLeftL (RegLang.ofS s) = RegLang.ofS (projLeftS s) :=
  RegMonoidLang.map_ofMonoid projLeftS s

@[simp] theorem projRightL_ofS {X : CommSet.{u}} {Y : CommSet.{v}}
    (s : TraceMonoid (X.oplus Y)) : projRightL (RegLang.ofS s) = RegLang.ofS (projRightS s) :=
  RegMonoidLang.map_ofMonoid projRightS s

@[simp] theorem diagL_ofS {X : CommSet.{u}} (s : TraceMonoid X) :
    diagL (RegLang.ofS s) = RegLang.ofS (diagS s) :=
  RegMonoidLang.map_ofMonoid diagS s

@[simp] theorem langHom_inlT {X : CommSet.{u}} {Y : CommSet.{v}} (e : FreePreKA X) :
    langHom (inlT e : FreePreKA (X.oplus Y)) = inlL (langHom e) := by
  have h : (langHom (X := X.oplus Y)).comp (inlT (X := X) (Y := Y)) = inlL.comp langHom :=
    FreePreKA.hom_ext fun x ↦ by
      rw [PreKleeneHom.comp_apply, PreKleeneHom.comp_apply, inlT_of]
      have hL : langHom (FreePreKA.of (X := X.oplus Y) (Sum.inl x)) =
          RegLang.of (X := X.oplus Y) (Sum.inl x) :=
        langHom_of (X := X.oplus Y) (Sum.inl x)
      rw [hL, langHom_of (X := X) x]
      change RegLang.ofS (TraceMonoid.of (Sum.inl x)) = inlL (RegLang.ofS (TraceMonoid.of x))
      rw [inlL_ofS, inlS_of]
  exact (PreKleeneHom.comp_apply langHom inlT e).symm.trans
    ((DFunLike.congr_fun h e).trans (PreKleeneHom.comp_apply inlL langHom e))

@[simp] theorem langHom_inrT {X : CommSet.{u}} {Y : CommSet.{v}} (e : FreePreKA Y) :
    langHom (inrT e : FreePreKA (X.oplus Y)) = inrL (langHom e) := by
  have h : (langHom (X := X.oplus Y)).comp (inrT (X := X) (Y := Y)) = inrL.comp langHom :=
    FreePreKA.hom_ext fun y ↦ by
      rw [PreKleeneHom.comp_apply, PreKleeneHom.comp_apply, inrT_of]
      have hR : langHom (FreePreKA.of (X := X.oplus Y) (Sum.inr y)) =
          RegLang.of (X := X.oplus Y) (Sum.inr y) :=
        langHom_of (X := X.oplus Y) (Sum.inr y)
      rw [hR, langHom_of (X := Y) y]
      change RegLang.ofS (TraceMonoid.of (Sum.inr y)) = inrL (RegLang.ofS (TraceMonoid.of y))
      rw [inrL_ofS, inrS_of]
  exact (PreKleeneHom.comp_apply langHom inrT e).symm.trans
    ((DFunLike.congr_fun h e).trans (PreKleeneHom.comp_apply inrL langHom e))

@[simp] theorem langHom_projLeftT {X : CommSet.{u}} {Y : CommSet.{v}}
    (e : FreePreKA (X.oplus Y)) : langHom (projLeftT e) = projLeftL (langHom e) := by
  have h : langHom.comp (projLeftT (X := X) (Y := Y)) = projLeftL.comp langHom :=
    FreePreKA.hom_ext fun a ↦ by
      rw [PreKleeneHom.comp_apply, PreKleeneHom.comp_apply]
      cases a with
      | inl x =>
          rw [projLeftT_of_inl, langHom_of (X := X) x]
          have hL : langHom (FreePreKA.of (X := X.oplus Y) (Sum.inl x)) =
              RegLang.of (X := X.oplus Y) (Sum.inl x) :=
            langHom_of (X := X.oplus Y) (Sum.inl x)
          rw [hL]
          change RegLang.of x = projLeftL (RegLang.ofS (TraceMonoid.of (Sum.inl x)))
          rw [projLeftL_ofS, projLeftS_of_inl]; rfl
      | inr y =>
          rw [projLeftT_of_inr, map_one]
          have hR : langHom (FreePreKA.of (X := X.oplus Y) (Sum.inr y)) =
              RegLang.of (X := X.oplus Y) (Sum.inr y) :=
            langHom_of (X := X.oplus Y) (Sum.inr y)
          rw [hR]
          change (1 : RegLang X) = projLeftL (RegLang.ofS (TraceMonoid.of (Sum.inr y)))
          rw [projLeftL_ofS, projLeftS_of_inr, map_one]
  exact (PreKleeneHom.comp_apply langHom projLeftT e).symm.trans
    ((DFunLike.congr_fun h e).trans (PreKleeneHom.comp_apply projLeftL langHom e))

@[simp] theorem langHom_projRightT {X : CommSet.{u}} {Y : CommSet.{v}}
    (e : FreePreKA (X.oplus Y)) : langHom (projRightT e) = projRightL (langHom e) := by
  have h : langHom.comp (projRightT (X := X) (Y := Y)) = projRightL.comp langHom :=
    FreePreKA.hom_ext fun a ↦ by
      rw [PreKleeneHom.comp_apply, PreKleeneHom.comp_apply]
      cases a with
      | inl x =>
          rw [projRightT_of_inl, map_one]
          have hL : langHom (FreePreKA.of (X := X.oplus Y) (Sum.inl x)) =
              RegLang.of (X := X.oplus Y) (Sum.inl x) :=
            langHom_of (X := X.oplus Y) (Sum.inl x)
          rw [hL]
          change (1 : RegLang Y) = projRightL (RegLang.ofS (TraceMonoid.of (Sum.inl x)))
          rw [projRightL_ofS, projRightS_of_inl, map_one]
      | inr y =>
          rw [projRightT_of_inr, langHom_of (X := Y) y]
          have hR : langHom (FreePreKA.of (X := X.oplus Y) (Sum.inr y)) =
              RegLang.of (X := X.oplus Y) (Sum.inr y) :=
            langHom_of (X := X.oplus Y) (Sum.inr y)
          rw [hR]
          change RegLang.of y = projRightL (RegLang.ofS (TraceMonoid.of (Sum.inr y)))
          rw [projRightL_ofS, projRightS_of_inr]; rfl
  exact (PreKleeneHom.comp_apply langHom projRightT e).symm.trans
    ((DFunLike.congr_fun h e).trans (PreKleeneHom.comp_apply projRightL langHom e))

@[simp] theorem langHom_diagT {X : CommSet.{u}} (e : FreePreKA X) :
    langHom (diagT e) = diagL (langHom e) := by
  have h : langHom.comp (diagT (X := X)) = diagL.comp langHom :=
    FreePreKA.hom_ext fun x ↦ by
      rw [PreKleeneHom.comp_apply, PreKleeneHom.comp_apply, diagT_of, map_mul, langHom_inlT,
        langHom_inrT, langHom_of (X := X) x]
      change inlL (RegLang.ofS (TraceMonoid.of x)) * inrL (RegLang.ofS (TraceMonoid.of x)) =
        diagL (RegLang.ofS (TraceMonoid.of x))
      rw [inlL_ofS, inrL_ofS, diagL_ofS, diagS_eq_inlS_mul_inrS, map_mul]
  exact (PreKleeneHom.comp_apply langHom diagT e).symm.trans
    ((DFunLike.congr_fun h e).trans (PreKleeneHom.comp_apply diagL langHom e))

end Papers.arxiv_2411_15979
