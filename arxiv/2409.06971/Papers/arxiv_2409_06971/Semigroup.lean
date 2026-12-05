module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Carolina Haase, Stefan
   Hoffmann, Mikhail Volkov, "Winning Strategies for the Synchronization Game on Subclasses of
   Finite Automata", arXiv:2409.06971, https://arxiv.org/abs/2409.06971, DOI:
   https://doi.org/10.4204/EPTCS.407.6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Basic.Finite.Defs

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Ring

/-! # Finite Semigroups, Ideals, Kernels, and Green's Relations

This module formalizes the foundational finite-semigroup definitions and lemmas of Sections 2.1
and 2.2 of Fernau, Haase, Hoffmann, and Volkov, *Winning Strategies for the Synchronization Game
on Subclasses of Finite Automata* (`arXiv:2409.06971`, DOI `10.4204/EPTCS.407.6`).

## Main definitions

* `IsSemigroupIdeal`, `semigroupKernel`: two-sided ideals and the kernel (least ideal) of a
  semigroup.
* `posPow`, `idempotentPow`: positive powers and the unique idempotent power `x^ω` in a finite
  semigroup.
* `semigroupProd`, `IsNilpotentOverKernelAt`, `IsNilpotentOverKernel`: `m`-nilpotency over the
  kernel.
* `GreenR`, `GreenL`, `GreenD`, `GreenJ`: Green's relations on a semigroup.
* `IsRegularElem`, `dClass`, `IsRegularDClass`, `IsDS`: regular elements, regular
  $\mathfrak{D}$-classes, and the class $\mathbf{DS}$ of semigroups whose regular
  $\mathfrak{D}$-classes form subsemigroups.

## Main results

* `isSemigroupIdeal_semigroupKernel`: every finite nonempty semigroup has a least ideal.
* `exists_posPow_isIdempotentElem`, `eq_of_posPow_isIdempotentElem`: existence and uniqueness of
  idempotent powers in finite semigroups.
* `greenJ_iff_greenD`, `greenR_of_greenRLe_greenJ`, `greenL_of_greenLLe_greenJ`: coincidence of
  $\mathfrak{J}$ and $\mathfrak{D}$ and stability in finite semigroups.
* `isRegularElem_of_greenD`: Green's Theorem 6 (every element in a regular $\mathfrak{D}$-class
  is regular).
-/

public section

namespace Papers.arxiv_2409_06971

universe u v

/-! ### Semigroup Ideals and Kernel -/

section Ideals

/-- A nonempty subset `I` of a semigroup `S` is a two-sided ideal if it is closed under left and
right multiplication by arbitrary elements of `S`. -/
structure IsSemigroupIdeal {S : Type u} [Semigroup S] (I : Set S) : Prop where
  /-- An ideal is nonempty. -/
  nonempty : I.Nonempty
  /-- Closed under left multiplication by any element of `S`. -/
  mul_mem_left : ∀ s : S, ∀ i ∈ I, s * i ∈ I
  /-- Closed under right multiplication by any element of `S`. -/
  mul_mem_right : ∀ s : S, ∀ i ∈ I, i * s ∈ I

/-- The kernel `Ker S` of a semigroup `S`, defined as the intersection of all two-sided ideals. -/
def semigroupKernel (S : Type u) [Semigroup S] : Set S :=
  {x : S | ∀ I : Set S, IsSemigroupIdeal I → x ∈ I}

variable {S : Type u} [Semigroup S]

/-- The whole semigroup `Set.univ` is an ideal whenever `S` is nonempty. -/
theorem isSemigroupIdeal_univ [Nonempty S] : IsSemigroupIdeal (Set.univ : Set S) :=
  ⟨Set.univ_nonempty, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- The intersection of two ideals in a semigroup is again an ideal (containing `i * j` for any
`i ∈ I` and `j ∈ J`). -/
theorem IsSemigroupIdeal.inter {I J : Set S} (hI : IsSemigroupIdeal I) (hJ : IsSemigroupIdeal J) :
    IsSemigroupIdeal (I ∩ J) := by
  obtain ⟨i, hi⟩ := hI.nonempty
  obtain ⟨j, hj⟩ := hJ.nonempty
  refine ⟨⟨i * j, hI.mul_mem_right j i hi, hJ.mul_mem_left i j hj⟩, ?_, ?_⟩
  · intro s x hx
    exact ⟨hI.mul_mem_left s x hx.1, hJ.mul_mem_left s x hx.2⟩
  · intro s x hx
    exact ⟨hI.mul_mem_right s x hx.1, hJ.mul_mem_right s x hx.2⟩

/-- Any ideal of a semigroup is closed under multiplication. -/
theorem IsSemigroupIdeal.mul_mem {I : Set S} (hI : IsSemigroupIdeal I) {a b : S} (ha : a ∈ I)
    (_hb : b ∈ I) : a * b ∈ I :=
  hI.mul_mem_right b a ha

/-- Every element of the kernel lies in every ideal of `S`. -/
theorem semigroupKernel_subset_of_isSemigroupIdeal {I : Set S} (hI : IsSemigroupIdeal I) :
    semigroupKernel S ⊆ I :=
  fun _ hx ↦ hx I hI

/-- Membership characterization of `semigroupKernel`. -/
theorem mem_semigroupKernel_iff {x : S} :
    x ∈ semigroupKernel S ↔ ∀ I : Set S, IsSemigroupIdeal I → x ∈ I :=
  Iff.rfl

private theorem isSemigroupIdeal_biInter_finset {F : Finset (Set S)} (hF : F.Nonempty)
    (hI : ∀ I ∈ F, IsSemigroupIdeal I) :
    IsSemigroupIdeal (⋂ I ∈ F, I) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact absurd hF Finset.not_nonempty_empty
  | insert I s hIs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hI I (Finset.mem_singleton_self I)
    · have hI₁ : IsSemigroupIdeal I := hI I (Finset.mem_insert_self I s)
      have hIs' : IsSemigroupIdeal (⋂ J ∈ s, J) :=
        ih hs (fun J hJ ↦ hI J (Finset.mem_insert_of_mem hJ))
      simpa [Set.biInter_insert] using hI₁.inter hIs'

/-- Every finite nonempty semigroup has a least ideal, namely `semigroupKernel S`. -/
theorem isSemigroupIdeal_semigroupKernel [Finite S] [Nonempty S] :
    IsSemigroupIdeal (semigroupKernel S) := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  let ideals : Finset (Set S) := Finset.univ.filter IsSemigroupIdeal
  have hne : ideals.Nonempty :=
    ⟨Set.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isSemigroupIdeal_univ⟩⟩
  have heq : semigroupKernel S = ⋂ I ∈ ideals, I := by
    ext x
    simp [semigroupKernel, ideals]
  rw [heq]
  exact isSemigroupIdeal_biInter_finset hne (fun I hI ↦ (Finset.mem_filter.mp hI).2)

/-- An ideal contained in every ideal of `S` equals `semigroupKernel S`. -/
theorem eq_semigroupKernel_of_isSemigroupIdeal {I : Set S} (hI : IsSemigroupIdeal I)
    (hmin : ∀ J : Set S, IsSemigroupIdeal J → I ⊆ J) :
    I = semigroupKernel S := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [mem_semigroupKernel_iff]
    exact fun J hJ ↦ hmin J hJ hx
  · exact semigroupKernel_subset_of_isSemigroupIdeal hI

/-- If `T` is a subsemigroup of `S` whose underlying set is an ideal of `S`, then the kernel of
`T` (viewed as a subset of `S`) is contained in the kernel of `S`. -/
theorem subtype_val_image_semigroupKernel_subset [Finite S] [Nonempty S]
    (T : Subsemigroup S) (hT : IsSemigroupIdeal (T : Set S)) :
    (Subtype.val '' semigroupKernel T) ⊆ semigroupKernel S := by
  have hKT : semigroupKernel S ⊆ (T : Set S) := semigroupKernel_subset_of_isSemigroupIdeal hT
  have hKS : IsSemigroupIdeal (semigroupKernel S) := isSemigroupIdeal_semigroupKernel
  let K : Set T := Subtype.val ⁻¹' semigroupKernel S
  have hK_ideal : IsSemigroupIdeal K := by
    obtain ⟨x, hx⟩ := hKS.nonempty
    refine ⟨⟨⟨x, hKT hx⟩, hx⟩, ?_, ?_⟩
    · intro s i hi
      exact hKS.mul_mem_left s.1 i.1 hi
    · intro s i hi
      exact hKS.mul_mem_right s.1 i.1 hi
  rintro _ ⟨x, hx, rfl⟩
  exact semigroupKernel_subset_of_isSemigroupIdeal hK_ideal hx

end Ideals

/-! ### Positive Powers, Products, and Nilpotency Over the Kernel -/

section PowersAndNilpotency

variable {S : Type u} [Semigroup S]

/-- Positive power `x ^ (n + 1)` in a semigroup (so `posPow x 0 = x`). -/
def posPow (x : S) : ℕ → S
  | 0 => x
  | n + 1 => posPow x n * x

/-- Zero-index equation for `posPow`. -/
@[simp]
theorem posPow_zero (x : S) : posPow x 0 = x := by rfl

/-- Successor equation for `posPow`. -/
@[simp]
theorem posPow_succ (x : S) (n : ℕ) : posPow x (n + 1) = posPow x n * x := by rfl

/-- Coercion of `posPow x n` into `WithOne S` equals `(x : WithOne S) ^ (n + 1)`. -/
theorem coe_posPow (x : S) (n : ℕ) :
    WithOne.coe (posPow x n) = (WithOne.coe x) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [posPow_succ, WithOne.coe_mul, ih, ← pow_succ]

/-- Multiplication law for positive powers: `x^(m+1) * x^(n+1) = x^(m+n+2)`. -/
theorem posPow_mul_posPow (x : S) (m n : ℕ) :
    posPow x m * posPow x n = posPow x (m + n + 1) := by
  apply WithOne.coe_injective
  rw [WithOne.coe_mul, coe_posPow, coe_posPow, coe_posPow, ← pow_add]
  congr 1
  omega

/-- Composition law for positive powers. -/
theorem posPow_posPow (x : S) (m n : ℕ) :
    posPow (posPow x m) n = posPow x ((m + 1) * (n + 1) - 1) := by
  apply WithOne.coe_injective
  rw [coe_posPow, coe_posPow, coe_posPow, ← pow_mul]
  have hpos : 1 ≤ (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
  have hexp : (m + 1) * (n + 1) - 1 + 1 = (m + 1) * (n + 1) := by omega
  rw [hexp]

/-- An idempotent element equals all of its positive powers. -/
theorem posPow_eq_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) (n : ℕ) :
    posPow e n = e := by
  induction n with
  | zero => rfl
  | succ n ih => rw [posPow_succ, ih, he.eq]

/-- Any semigroup homomorphism preserves positive powers. -/
theorem map_posPow {T : Type v} [Semigroup T] (f : S →ₙ* T) (x : S) (n : ℕ) :
    f (posPow x n) = posPow (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [posPow_succ, posPow_succ, map_mul, ih]

/-- Every element of a finite semigroup has an idempotent positive power. -/
theorem exists_posPow_isIdempotentElem [Finite S] (x : S) :
    ∃ n : ℕ, IsIdempotentElem (posPow x n) := by
  obtain ⟨i, j, hij, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ posPow x k)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm)
  set d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hstep : ∀ k : ℕ, i ≤ k → posPow x k = posPow x (k + d) := by
    intro k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction r with
    | zero =>
      simp only [Nat.add_zero]
      have hji : i + d = j := Nat.add_sub_of_le hlt.le
      rw [hji]
      exact heq
    | succ r ih =>
      have h1 : i + (r + 1) = (i + r) + 1 := by omega
      have h2 : i + r + 1 + d = (i + r + d) + 1 := by omega
      rw [h1, h2, posPow_succ, posPow_succ, ih (by omega)]
  have hmul : ∀ m : ℕ, ∀ k : ℕ, i ≤ k → posPow x k = posPow x (k + m * d) := by
    intro m
    induction m with
    | zero => intro k _; simp
    | succ m ih =>
      intro k hk
      rw [ih k hk, hstep (k + m * d) (by omega)]
      congr 1
      ring
  set t := i + 1
  have htd : t ≤ t * d := Nat.le_mul_of_pos_right t hd
  refine ⟨t * d - 1, ?_⟩
  rw [isIdempotentElem_iff, posPow_mul_posPow]
  have hge : i ≤ t * d - 1 := by omega
  have hidx : t * d - 1 + (t * d - 1) + 1 = (t * d - 1) + t * d := by omega
  rw [hidx]
  exact (hmul t (t * d - 1) hge).symm

/-- The idempotent positive power of an element in a finite semigroup is unique. -/
theorem eq_of_posPow_isIdempotentElem {x : S} {m n : ℕ}
    (hm : IsIdempotentElem (posPow x m)) (hn : IsIdempotentElem (posPow x n)) :
    posPow x m = posPow x n := by
  have h1 : posPow (posPow x m) n = posPow x m := posPow_eq_of_isIdempotentElem hm n
  have h2 : posPow (posPow x n) m = posPow x n := posPow_eq_of_isIdempotentElem hn m
  rw [posPow_posPow] at h1 h2
  rw [← h1, ← h2, Nat.mul_comm]

/-- The unique idempotent positive power `x^ω` of an element `x` in a finite semigroup. -/
noncomputable def idempotentPow [Finite S] (x : S) : S :=
  posPow x (Classical.choose (exists_posPow_isIdempotentElem x))

/-- `idempotentPow x` is idempotent. -/
theorem isIdempotentElem_idempotentPow [Finite S] (x : S) :
    IsIdempotentElem (idempotentPow x) :=
  Classical.choose_spec (exists_posPow_isIdempotentElem x)

/-- `idempotentPow x` is a positive power of `x`. -/
theorem exists_posPow_eq_idempotentPow [Finite S] (x : S) :
    ∃ n : ℕ, posPow x n = idempotentPow x :=
  ⟨Classical.choose (exists_posPow_isIdempotentElem x), rfl⟩

/-- Any idempotent positive power of `x` equals `idempotentPow x`. -/
theorem eq_idempotentPow_of_posPow [Finite S] {x : S} {n : ℕ}
    (hn : IsIdempotentElem (posPow x n)) :
    posPow x n = idempotentPow x :=
  eq_of_posPow_isIdempotentElem hn (isIdempotentElem_idempotentPow x)

/-- An idempotent element is its own idempotent power. -/
theorem idempotentPow_eq_of_isIdempotentElem [Finite S] {e : S} (he : IsIdempotentElem e) :
    idempotentPow e = e :=
  (eq_idempotentPow_of_posPow (n := 0) (by simpa using he)).symm

/-- Any semigroup homomorphism between finite semigroups commutes with `idempotentPow`. -/
theorem map_idempotentPow {T : Type v} [Semigroup T] [Finite S] [Finite T]
    (f : S →ₙ* T) (x : S) :
    f (idempotentPow x) = idempotentPow (f x) := by
  obtain ⟨n, hn⟩ := exists_posPow_eq_idempotentPow x
  have hid : IsIdempotentElem (posPow (f x) n) := by
    rw [← map_posPow, hn]
    exact (isIdempotentElem_idempotentPow x).map f
  rw [← hn, map_posPow]
  exact eq_idempotentPow_of_posPow hid

/-- Every subsemigroup is closed under `posPow`. -/
theorem Subsemigroup.posPow_mem (T : Subsemigroup S) {x : S} (hx : x ∈ T) (n : ℕ) :
    posPow x n ∈ T := by
  induction n with
  | zero => exact hx
  | succ n ih => exact T.mul_mem ih hx

/-- Every ideal is closed under `posPow`. -/
theorem IsSemigroupIdeal.posPow_mem {I : Set S} (hI : IsSemigroupIdeal I) {x : S} (hx : x ∈ I)
    (n : ℕ) : posPow x n ∈ I := by
  induction n with
  | zero => exact hx
  | succ n ih => exact hI.mul_mem_right x _ ih

/-- Left-associated product of a nonempty sequence `a :: l` in a semigroup. -/
def semigroupProd (a : S) (l : List S) : S :=
  l.foldl (· * ·) a

/-- Product of a single element. -/
@[simp]
theorem semigroupProd_nil (a : S) : semigroupProd a [] = a := by rfl

/-- Product of `a :: b :: l`. -/
@[simp]
theorem semigroupProd_cons (a b : S) (l : List S) :
    semigroupProd a (b :: l) = semigroupProd (a * b) l := by rfl

/-- Product over an appended list. -/
theorem semigroupProd_append (a : S) (l₁ l₂ : List S) :
    semigroupProd a (l₁ ++ l₂) = semigroupProd (semigroupProd a l₁) l₂ := by
  simp [semigroupProd, List.foldl_append]

/-- Product with a singleton appended on the right. -/
theorem semigroupProd_concat (a : S) (l : List S) (b : S) :
    semigroupProd a (l ++ [b]) = semigroupProd a l * b := by
  simp [semigroupProd]

/-- Factoring out the leftmost multiplier from `semigroupProd`. -/
theorem semigroupProd_mul_left (a b : S) (l : List S) :
    semigroupProd (a * b) l = a * semigroupProd b l := by
  induction l generalizing a b with
  | nil => rfl
  | cons c l ih =>
    simp only [semigroupProd_cons]
    rw [mul_assoc, ih]

/-- Product of a concatenated list split into two nonempty parts. -/
theorem semigroupProd_append_cons (a : S) (l₁ : List S) (b : S) (l₂ : List S) :
    semigroupProd a (l₁ ++ b :: l₂) = semigroupProd a l₁ * semigroupProd b l₂ := by
  rw [semigroupProd_append, semigroupProd_cons, semigroupProd_mul_left]

/-- Any semigroup homomorphism commutes with `semigroupProd`. -/
theorem map_semigroupProd {T : Type v} [Semigroup T] (f : S →ₙ* T) (a : S) (l : List S) :
    f (semigroupProd a l) = semigroupProd (f a) (l.map f) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [semigroupProd_cons, List.map_cons]
    rw [ih, map_mul]

end PowersAndNilpotency

section Nilpotency

/-- A semigroup `S` is `m`-nilpotent over its kernel (`m ≥ 1`) if every product of `m` elements of
`S` belongs to `semigroupKernel S`. -/
def IsNilpotentOverKernelAt (S : Type u) [Semigroup S] (m : ℕ) : Prop :=
  0 < m ∧ ∀ (a : S) (l : List S), l.length + 1 = m → semigroupProd a l ∈ semigroupKernel S

/-- A semigroup `S` is nilpotent over its kernel if it is `m`-nilpotent over its kernel for some
positive integer `m`. -/
def IsNilpotentOverKernel (S : Type u) [Semigroup S] : Prop :=
  ∃ m : ℕ, IsNilpotentOverKernelAt S m

variable {S : Type u} [Semigroup S]

/-- Characterization of `IsNilpotentOverKernelAt`. -/
theorem isNilpotentOverKernelAt_iff {m : ℕ} :
    IsNilpotentOverKernelAt S m ↔
      0 < m ∧ ∀ (a : S) (l : List S), l.length + 1 = m → semigroupProd a l ∈ semigroupKernel S := by
  rfl

/-- Characterization of `IsNilpotentOverKernel`. -/
theorem isNilpotentOverKernel_iff :
    IsNilpotentOverKernel S ↔ ∃ m : ℕ, IsNilpotentOverKernelAt S m := by
  rfl

end Nilpotency

/-! ### Green's Relations, Stability, and Regular Elements -/

section GreensRelations

variable {S : Type u} [Semigroup S]

/-- Green's `R`-preorder: `a ≤_R b` iff `a = b` or `a = b * s` for some `s ∈ S`. -/
def GreenRLe (a b : S) : Prop :=
  ∃ s : WithOne S, (a : WithOne S) = (b : WithOne S) * s

/-- Characterization of `GreenRLe`. -/
theorem greenRLe_iff {a b : S} :
    GreenRLe a b ↔ ∃ s : WithOne S, (a : WithOne S) = (b : WithOne S) * s := by
  rfl

/-- Green's `L`-preorder: `a ≤_L b` iff `a = b` or `a = s * b` for some `s ∈ S`. -/
def GreenLLe (a b : S) : Prop :=
  ∃ s : WithOne S, (a : WithOne S) = s * (b : WithOne S)

/-- Characterization of `GreenLLe`. -/
theorem greenLLe_iff {a b : S} :
    GreenLLe a b ↔ ∃ s : WithOne S, (a : WithOne S) = s * (b : WithOne S) := by
  rfl

/-- Green's `J`-preorder: `a ≤_J b` iff `a ∈ S¹ b S¹`. -/
def GreenJLe (a b : S) : Prop :=
  ∃ u v : WithOne S, (a : WithOne S) = u * (b : WithOne S) * v

/-- Characterization of `GreenJLe`. -/
theorem greenJLe_iff {a b : S} :
    GreenJLe a b ↔ ∃ u v : WithOne S, (a : WithOne S) = u * (b : WithOne S) * v := by
  rfl

/-- Green's relation `R`: `a R b` iff `a = b` or `a = b * s` and `b = a * t` for some `s, t`. -/
def GreenR (a b : S) : Prop :=
  GreenRLe a b ∧ GreenRLe b a

/-- Characterization of `GreenR` via `GreenRLe`. -/
theorem greenR_iff_greenRLe {a b : S} : GreenR a b ↔ GreenRLe a b ∧ GreenRLe b a := by
  rfl

/-- Green's relation `L`: `a L b` iff `a = b` or `a = s * b` and `b = t * a` for some `s, t`. -/
def GreenL (a b : S) : Prop :=
  GreenLLe a b ∧ GreenLLe b a

/-- Characterization of `GreenL` via `GreenLLe`. -/
theorem greenL_iff_greenLLe {a b : S} : GreenL a b ↔ GreenLLe a b ∧ GreenLLe b a := by
  rfl

/-- Green's relation `D`: `a D b` iff `a R c` and `c L b` for some `c ∈ S`. -/
def GreenD (a b : S) : Prop :=
  ∃ c : S, GreenR a c ∧ GreenL c b

/-- Characterization of `GreenD`. -/
theorem greenD_iff {a b : S} : GreenD a b ↔ ∃ c : S, GreenR a c ∧ GreenL c b := by
  rfl

/-- Green's relation `J`: `a J b` iff `a ≤_J b` and `b ≤_J a`. -/
def GreenJ (a b : S) : Prop :=
  GreenJLe a b ∧ GreenJLe b a

/-- Characterization of `GreenJ` via `GreenJLe`. -/
theorem greenJ_iff_greenJLe {a b : S} : GreenJ a b ↔ GreenJLe a b ∧ GreenJLe b a := by
  rfl

/-- Equivalence with the paper's explicit disjunction definition of `GreenR`. -/
theorem greenR_iff {a b : S} :
    GreenR a b ↔ a = b ∨ ∃ s t : S, a = b * s ∧ b = a * t := by
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    cases s using WithOne.cases_on with
    | one =>
      left
      exact WithOne.coe_injective (by simpa using hs)
    | coe s' =>
      cases t using WithOne.cases_on with
      | one =>
        left
        exact (WithOne.coe_injective (by simpa using ht)).symm
      | coe t' =>
        right
        refine ⟨s', t', ?_, ?_⟩
        · exact WithOne.coe_injective (by simpa [WithOne.coe_mul] using hs)
        · exact WithOne.coe_injective (by simpa [WithOne.coe_mul] using ht)
  · rintro (rfl | ⟨s, t, hs, ht⟩)
    · exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩
    · refine ⟨⟨s, ?_⟩, ⟨t, ?_⟩⟩
      · simp [hs, WithOne.coe_mul]
      · simp [ht, WithOne.coe_mul]

/-- Equivalence with the paper's explicit disjunction definition of `GreenL`. -/
theorem greenL_iff {a b : S} :
    GreenL a b ↔ a = b ∨ ∃ s t : S, a = s * b ∧ b = t * a := by
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    cases s using WithOne.cases_on with
    | one =>
      left
      exact WithOne.coe_injective (by simpa using hs)
    | coe s' =>
      cases t using WithOne.cases_on with
      | one =>
        left
        exact (WithOne.coe_injective (by simpa using ht)).symm
      | coe t' =>
        right
        refine ⟨s', t', ?_, ?_⟩
        · exact WithOne.coe_injective (by simpa [WithOne.coe_mul] using hs)
        · exact WithOne.coe_injective (by simpa [WithOne.coe_mul] using ht)
  · rintro (rfl | ⟨s, t, hs, ht⟩)
    · exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩
    · refine ⟨⟨s, ?_⟩, ⟨t, ?_⟩⟩
      · simp [hs, WithOne.coe_mul]
      · simp [ht, WithOne.coe_mul]

/-- Reflexivity of `GreenRLe`. -/
theorem greenRLe_refl (a : S) : GreenRLe a a := ⟨1, by simp⟩

/-- Transitivity of `GreenRLe`. -/
theorem greenRLe_trans {a b c : S} (h1 : GreenRLe a b) (h2 : GreenRLe b c) : GreenRLe a c := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  exact ⟨t * s, by rw [hs, ht, mul_assoc]⟩

/-- Reflexivity of `GreenLLe`. -/
theorem greenLLe_refl (a : S) : GreenLLe a a := ⟨1, by simp⟩

/-- Transitivity of `GreenLLe`. -/
theorem greenLLe_trans {a b c : S} (h1 : GreenLLe a b) (h2 : GreenLLe b c) : GreenLLe a c := by
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  exact ⟨s * t, by rw [hs, ht, mul_assoc]⟩

/-- Reflexivity of `GreenJLe`. -/
theorem greenJLe_refl (a : S) : GreenJLe a a := ⟨1, 1, by simp⟩

/-- Transitivity of `GreenJLe`. -/
theorem greenJLe_trans {a b c : S} (h1 : GreenJLe a b) (h2 : GreenJLe b c) : GreenJLe a c := by
  obtain ⟨u₁, v₁, h1⟩ := h1
  obtain ⟨u₂, v₂, h2⟩ := h2
  refine ⟨u₁ * u₂, v₂ * v₁, ?_⟩
  rw [h1, h2]
  simp only [mul_assoc]

/-- `a * b ≤_J a`. -/
theorem greenJLe_mul_left (a b : S) : GreenJLe (a * b) a :=
  ⟨1, b, by simp [WithOne.coe_mul]⟩

/-- `a * b ≤_J b`. -/
theorem greenJLe_mul_right (a b : S) : GreenJLe (a * b) b :=
  ⟨a, 1, by simp [WithOne.coe_mul]⟩

/-- Positive powers are `≤_J`-below the base element. -/
theorem greenJLe_posPow (a : S) (n : ℕ) : GreenJLe (posPow a n) a := by
  induction n with
  | zero => exact greenJLe_refl a
  | succ n ih => exact greenJLe_trans (greenJLe_mul_left _ _) ih

/-- `GreenRLe` implies `GreenJLe`. -/
theorem greenJLe_of_greenRLe {a b : S} (h : GreenRLe a b) : GreenJLe a b := by
  obtain ⟨s, hs⟩ := h
  exact ⟨1, s, by simpa using hs⟩

/-- `GreenLLe` implies `GreenJLe`. -/
theorem greenJLe_of_greenLLe {a b : S} (h : GreenLLe a b) : GreenJLe a b := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, 1, by simpa using hs⟩

/-- Reflexivity of `GreenR`. -/
theorem greenR_refl (a : S) : GreenR a a := ⟨greenRLe_refl a, greenRLe_refl a⟩

/-- Symmetry of `GreenR`. -/
theorem greenR_symm {a b : S} (h : GreenR a b) : GreenR b a := ⟨h.2, h.1⟩

/-- Transitivity of `GreenR`. -/
theorem greenR_trans {a b c : S} (h1 : GreenR a b) (h2 : GreenR b c) : GreenR a c :=
  ⟨greenRLe_trans h1.1 h2.1, greenRLe_trans h2.2 h1.2⟩

/-- Reflexivity of `GreenL`. -/
theorem greenL_refl (a : S) : GreenL a a := ⟨greenLLe_refl a, greenLLe_refl a⟩

/-- Symmetry of `GreenL`. -/
theorem greenL_symm {a b : S} (h : GreenL a b) : GreenL b a := ⟨h.2, h.1⟩

/-- Transitivity of `GreenL`. -/
theorem greenL_trans {a b c : S} (h1 : GreenL a b) (h2 : GreenL b c) : GreenL a c :=
  ⟨greenLLe_trans h1.1 h2.1, greenLLe_trans h2.2 h1.2⟩

/-- Reflexivity of `GreenJ`. -/
theorem greenJ_refl (a : S) : GreenJ a a := ⟨greenJLe_refl a, greenJLe_refl a⟩

/-- Symmetry of `GreenJ`. -/
theorem greenJ_symm {a b : S} (h : GreenJ a b) : GreenJ b a := ⟨h.2, h.1⟩

/-- Transitivity of `GreenJ`. -/
theorem greenJ_trans {a b c : S} (h1 : GreenJ a b) (h2 : GreenJ b c) : GreenJ a c :=
  ⟨greenJLe_trans h1.1 h2.1, greenJLe_trans h2.2 h1.2⟩

/-- Product of a `WithOne S` element on the left and a semigroup element on the right lies
in `S`. -/
theorem withOne_mul_coe_exists (u : WithOne S) (a : S) :
    ∃ d : S, (d : WithOne S) = u * (a : WithOne S) := by
  cases u using WithOne.cases_on with
  | one => exact ⟨a, by simp⟩
  | coe u' => exact ⟨u' * a, by simp [WithOne.coe_mul]⟩

/-- Product of a semigroup element on the left and a `WithOne S` element on the right lies
in `S`. -/
theorem coe_mul_withOne_exists (a : S) (v : WithOne S) :
    ∃ d : S, (d : WithOne S) = (a : WithOne S) * v := by
  cases v using WithOne.cases_on with
  | one => exact ⟨a, by simp⟩
  | coe v' => exact ⟨a * v', by simp [WithOne.coe_mul]⟩

/-- Commutation of Green's relations `R` and `L`: `R ∘ L = L ∘ R`. -/
theorem greenD_iff_exists_greenL_greenR {a b : S} :
    GreenD a b ↔ ∃ d : S, GreenL a d ∧ GreenR d b := by
  constructor
  · rintro ⟨c, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩
    obtain ⟨d, hd⟩ := withOne_mul_coe_exists y a
    refine ⟨d, ⟨⟨x, ?_⟩, ⟨y, hd⟩⟩, ⟨⟨u, ?_⟩, ⟨v, ?_⟩⟩⟩
    · calc
        (a : WithOne S) = c * u := hu
        _ = (x * b) * u := by rw [hx]
        _ = x * (y * c) * u := by rw [hy]
        _ = x * (y * (c * u)) := by simp only [mul_assoc]
        _ = x * (y * a) := by rw [← hu]
        _ = x * d := by rw [← hd]
    · calc
        (d : WithOne S) = y * a := hd
        _ = y * (c * u) := by rw [hu]
        _ = (y * c) * u := by rw [mul_assoc]
        _ = b * u := by rw [← hy]
    · calc
        (b : WithOne S) = y * c := hy
        _ = y * (a * v) := by rw [hv]
        _ = (y * a) * v := by rw [mul_assoc]
        _ = d * v := by rw [← hd]
  · rintro ⟨d, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ⟨⟨u, hu⟩, ⟨v, hv⟩⟩⟩
    obtain ⟨c, hc⟩ := coe_mul_withOne_exists a v
    refine ⟨c, ⟨⟨u, ?_⟩, ⟨v, hc⟩⟩, ⟨⟨x, ?_⟩, ⟨y, ?_⟩⟩⟩
    · calc
        (a : WithOne S) = x * d := hx
        _ = x * (b * u) := by rw [hu]
        _ = x * ((d * v) * u) := by rw [hv]
        _ = ((x * d) * v) * u := by simp only [mul_assoc]
        _ = (a * v) * u := by rw [← hx]
        _ = c * u := by rw [← hc]
    · calc
        (c : WithOne S) = a * v := hc
        _ = (x * d) * v := by rw [hx]
        _ = x * (d * v) := by rw [mul_assoc]
        _ = x * b := by rw [← hv]
    · calc
        (b : WithOne S) = d * v := hv
        _ = (y * a) * v := by rw [hy]
        _ = y * (a * v) := by rw [mul_assoc]
        _ = y * c := by rw [← hc]

/-- Reflexivity of `GreenD`. -/
theorem greenD_refl (a : S) : GreenD a a := ⟨a, greenR_refl a, greenL_refl a⟩

/-- Symmetry of `GreenD`. -/
theorem greenD_symm {a b : S} (h : GreenD a b) : GreenD b a := by
  obtain ⟨c, hR, hL⟩ := h
  exact greenD_iff_exists_greenL_greenR.mpr ⟨c, greenL_symm hL, greenR_symm hR⟩

/-- Transitivity of `GreenD`. -/
theorem greenD_trans {a b c : S} (h1 : GreenD a b) (h2 : GreenD b c) : GreenD a c := by
  obtain ⟨x, hax, hxb⟩ := h1
  obtain ⟨y, hby, hyc⟩ := h2
  obtain ⟨d, hxd, hdy⟩ := greenD_iff_exists_greenL_greenR.mpr ⟨b, hxb, hby⟩
  exact ⟨d, greenR_trans hax hxd, greenL_trans hdy hyc⟩

/-- `GreenR` implies `GreenD`. -/
theorem greenD_of_greenR {a b : S} (h : GreenR a b) : GreenD a b :=
  ⟨b, h, greenL_refl b⟩

/-- `GreenL` implies `GreenD`. -/
theorem greenD_of_greenL {a b : S} (h : GreenL a b) : GreenD a b :=
  ⟨a, greenR_refl a, h⟩

/-- `GreenD` implies `GreenJ`. -/
theorem greenJ_of_greenD {a b : S} (h : GreenD a b) : GreenJ a b := by
  obtain ⟨c, hR, hL⟩ := h
  exact greenJ_trans ⟨greenJLe_of_greenRLe hR.1, greenJLe_of_greenRLe hR.2⟩
    ⟨greenJLe_of_greenLLe hL.1, greenJLe_of_greenLLe hL.2⟩

private theorem withOne_pow_idempotent [Finite S] (x : WithOne S) :
    ∃ n : ℕ, 0 < n ∧ x ^ n * x ^ n = x ^ n := by
  let _ : Fintype S := Fintype.ofFinite S
  have : Finite (WithOne S) := inferInstanceAs (Finite (Option S))
  obtain ⟨k, hk⟩ := exists_posPow_isIdempotentElem x
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  have hpow : ∀ m : ℕ, posPow x m = x ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [posPow_succ, ih, ← pow_succ]
  rw [← hpow k]
  exact hk.eq

private theorem withOne_common_pow_idempotent [Finite S] (x y : WithOne S) :
    ∃ n : ℕ, 0 < n ∧ x ^ n * x ^ n = x ^ n ∧ y ^ n * y ^ n = y ^ n := by
  obtain ⟨n₁, hn₁, hx⟩ := withOne_pow_idempotent x
  obtain ⟨n₂, hn₂, hy⟩ := withOne_pow_idempotent y
  have hmul : ∀ (z : WithOne S) (a b : ℕ), 0 < b → z ^ a * z ^ a = z ^ a →
      z ^ (a * b) = z ^ a := by
    intro z a b hb hz
    cases b with
    | zero => exact absurd hb (lt_irrefl 0)
    | succ b =>
      induction b with
      | zero => simp
      | succ b ih =>
        have hstep : a * (b + 1 + 1) = a * (b + 1) + a := by ring
        rw [hstep, pow_add, ih (Nat.succ_pos b), hz]
  refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_, ?_⟩
  · rw [hmul x n₁ n₂ hn₂ hx]
    exact hx
  · rw [Nat.mul_comm, hmul y n₂ n₁ hn₁ hy]
    exact hy

private theorem mul_pow_eq_of_eq_mul_mul {M : Type*} [Monoid M] {b x y : M}
    (h : b = x * b * y) : ∀ k : ℕ, b = x ^ k * b * y ^ k
  | 0 => by simp
  | k + 1 => by
    calc
      b = x ^ k * b * y ^ k := mul_pow_eq_of_eq_mul_mul h k
      _ = x ^ k * (x * b * y) * y ^ k := by rw [← h]
      _ = (x ^ k * x) * b * (y * y ^ k) := by simp only [mul_assoc]
      _ = x ^ (k + 1) * b * y ^ (k + 1) := by rw [pow_succ, pow_succ']

/-- In any finite semigroup, Green's relations `J` and `D` coincide. -/
theorem greenJ_iff_greenD [Finite S] {a b : S} : GreenJ a b ↔ GreenD a b := by
  refine ⟨?_, greenJ_of_greenD⟩
  rintro ⟨⟨u, v, huv⟩, ⟨x, y, hxy⟩⟩
  have hb : (b : WithOne S) = (x * u) * (b : WithOne S) * (v * y) := by
    calc
      (b : WithOne S) = x * (a : WithOne S) * y := hxy
      _ = x * (u * (b : WithOne S) * v) * y := by rw [huv]
      _ = (x * u) * (b : WithOne S) * (v * y) := by simp only [mul_assoc]
  obtain ⟨n, hn, hxu_id, hvy_id⟩ := withOne_common_pow_idempotent (x * u) (v * y)
  have hbn : (b : WithOne S) = (x * u) ^ n * (b : WithOne S) * (v * y) ^ n :=
    mul_pow_eq_of_eq_mul_mul hb n
  have hleft : (x * u) ^ n * (b : WithOne S) = (b : WithOne S) := by
    calc
      (x * u) ^ n * (b : WithOne S)
          = (x * u) ^ n * ((x * u) ^ n * (b : WithOne S) * (v * y) ^ n) := by rw [← hbn]
      _ = ((x * u) ^ n * (x * u) ^ n) * (b : WithOne S) * (v * y) ^ n := by simp only [mul_assoc]
      _ = (x * u) ^ n * (b : WithOne S) * (v * y) ^ n := by rw [hxu_id]
      _ = (b : WithOne S) := hbn.symm
  have hright : (b : WithOne S) * (v * y) ^ n = (b : WithOne S) := by
    calc
      (b : WithOne S) * (v * y) ^ n
          = ((x * u) ^ n * (b : WithOne S) * (v * y) ^ n) * (v * y) ^ n := by rw [← hbn]
      _ = (x * u) ^ n * (b : WithOne S) * ((v * y) ^ n * (v * y) ^ n) := by simp only [mul_assoc]
      _ = (x * u) ^ n * (b : WithOne S) * (v * y) ^ n := by rw [hvy_id]
      _ = (b : WithOne S) := hbn.symm
  obtain ⟨c, hc⟩ := withOne_mul_coe_exists u b
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine ⟨c, ⟨⟨v, ?_⟩, ⟨y * (v * y) ^ k, ?_⟩⟩, ⟨⟨u, hc⟩, ⟨(x * u) ^ k * x, ?_⟩⟩⟩
  · rw [huv, ← hc]
  · calc
      (c : WithOne S) = u * b := hc
      _ = u * (b * (v * y) ^ (k + 1)) := by rw [hright]
      _ = u * (b * (v * y * (v * y) ^ k)) := by rw [pow_succ']
      _ = (u * b * v) * (y * (v * y) ^ k) := by simp only [mul_assoc]
      _ = a * (y * (v * y) ^ k) := by rw [← huv]
  · calc
      (b : WithOne S) = (x * u) ^ (k + 1) * b := hleft.symm
      _ = (x * u) ^ k * (x * u) * b := by rw [pow_succ]
      _ = ((x * u) ^ k * x) * (u * b) := by simp only [mul_assoc]
      _ = ((x * u) ^ k * x) * c := by rw [← hc]

/-- Stability on the right in finite semigroups: `a ≤_R b` and `a J b` imply `a R b`. -/
theorem greenR_of_greenRLe_greenJ [Finite S] {a b : S} (hR : GreenRLe a b) (hJ : GreenJ a b) :
    GreenR a b := by
  refine ⟨hR, ?_⟩
  obtain ⟨u, hu⟩ := hR
  obtain ⟨x, y, hxy⟩ := hJ.2
  have hb : (b : WithOne S) = x * (b : WithOne S) * (u * y) := by
    calc
      (b : WithOne S) = x * (a : WithOne S) * y := hxy
      _ = x * ((b : WithOne S) * u) * y := by rw [hu]
      _ = x * (b : WithOne S) * (u * y) := by simp only [mul_assoc]
  obtain ⟨n, hn, huy_id⟩ := withOne_pow_idempotent (u * y)
  have hbn : (b : WithOne S) = x ^ n * (b : WithOne S) * (u * y) ^ n :=
    mul_pow_eq_of_eq_mul_mul hb n
  have hright : (b : WithOne S) * (u * y) ^ n = (b : WithOne S) := by
    calc
      (b : WithOne S) * (u * y) ^ n
          = (x ^ n * (b : WithOne S) * (u * y) ^ n) * (u * y) ^ n := by rw [← hbn]
      _ = x ^ n * (b : WithOne S) * ((u * y) ^ n * (u * y) ^ n) := by simp only [mul_assoc]
      _ = x ^ n * (b : WithOne S) * (u * y) ^ n := by rw [huy_id]
      _ = (b : WithOne S) := hbn.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine ⟨y * (u * y) ^ k, ?_⟩
  calc
    (b : WithOne S) = b * (u * y) ^ (k + 1) := hright.symm
    _ = b * (u * y * (u * y) ^ k) := by rw [pow_succ']
    _ = (b * u) * (y * (u * y) ^ k) := by simp only [mul_assoc]
    _ = a * (y * (u * y) ^ k) := by rw [← hu]

/-- Stability on the left in finite semigroups: `a ≤_L b` and `a J b` imply `a L b`. -/
theorem greenL_of_greenLLe_greenJ [Finite S] {a b : S} (hL : GreenLLe a b) (hJ : GreenJ a b) :
    GreenL a b := by
  refine ⟨hL, ?_⟩
  obtain ⟨u, hu⟩ := hL
  obtain ⟨x, y, hxy⟩ := hJ.2
  have hb : (b : WithOne S) = (x * u) * (b : WithOne S) * y := by
    calc
      (b : WithOne S) = x * (a : WithOne S) * y := hxy
      _ = x * (u * (b : WithOne S)) * y := by rw [hu]
      _ = (x * u) * (b : WithOne S) * y := by simp only [mul_assoc]
  obtain ⟨n, hn, hxu_id⟩ := withOne_pow_idempotent (x * u)
  have hbn : (b : WithOne S) = (x * u) ^ n * (b : WithOne S) * y ^ n :=
    mul_pow_eq_of_eq_mul_mul hb n
  have hleft : (x * u) ^ n * (b : WithOne S) = (b : WithOne S) := by
    calc
      (x * u) ^ n * (b : WithOne S)
          = (x * u) ^ n * ((x * u) ^ n * (b : WithOne S) * y ^ n) := by rw [← hbn]
      _ = ((x * u) ^ n * (x * u) ^ n) * (b : WithOne S) * y ^ n := by simp only [mul_assoc]
      _ = (x * u) ^ n * (b : WithOne S) * y ^ n := by rw [hxu_id]
      _ = (b : WithOne S) := hbn.symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine ⟨(x * u) ^ k * x, ?_⟩
  calc
    (b : WithOne S) = (x * u) ^ (k + 1) * b := hleft.symm
    _ = (x * u) ^ k * (x * u) * b := by rw [pow_succ]
    _ = ((x * u) ^ k * x) * (u * b) := by simp only [mul_assoc]
    _ = ((x * u) ^ k * x) * a := by rw [← hu]

/-- An element `a` of a semigroup `S` is regular if `a * s * a = a` for some `s ∈ S`. -/
def IsRegularElem (a : S) : Prop :=
  ∃ s : S, a * s * a = a

/-- Characterization of `IsRegularElem`. -/
theorem isRegularElem_iff {a : S} : IsRegularElem a ↔ ∃ s : S, a * s * a = a := by
  rfl

/-- Every idempotent element is regular. -/
theorem isRegularElem_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) : IsRegularElem e :=
  ⟨e, by rw [he.eq, he.eq]⟩

private theorem isRegularElem_of_greenR {a c : S} (ha : IsRegularElem a) (hR : GreenR a c) :
    IsRegularElem c := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hR
  obtain ⟨us, hus⟩ := withOne_mul_coe_exists u s
  refine ⟨us, WithOne.coe_injective ?_⟩
  calc
    WithOne.coe (c * us * c) = (c : WithOne S) * (u * s) * c := by
      simp [WithOne.coe_mul, hus]
    _ = (c * u) * s * (a * v) := by rw [hv]; simp only [mul_assoc]
    _ = (a * s * a) * v := by rw [← hu]; simp only [mul_assoc]
    _ = a * v := by rw [← WithOne.coe_mul, ← WithOne.coe_mul, hs]
    _ = c := hv.symm

private theorem isRegularElem_of_greenL {c b : S} (hc : IsRegularElem c) (hL : GreenL c b) :
    IsRegularElem b := by
  obtain ⟨t, ht⟩ := hc
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hL
  obtain ⟨tx, htx⟩ := coe_mul_withOne_exists t x
  refine ⟨tx, WithOne.coe_injective ?_⟩
  calc
    WithOne.coe (b * tx * b) = (b : WithOne S) * (t * x) * b := by
      simp [WithOne.coe_mul, htx]
    _ = (y * c) * t * (x * b) := by rw [hy]; simp only [mul_assoc]
    _ = y * (c * t * c) := by rw [← hx]; simp only [mul_assoc]
    _ = y * c := by rw [← WithOne.coe_mul, ← WithOne.coe_mul, ht]
    _ = b := hy.symm

/-- Green's Theorem 6: if a `D`-class contains a regular element, every element in it is regular. -/
theorem isRegularElem_of_greenD {a b : S} (ha : IsRegularElem a) (hD : GreenD a b) :
    IsRegularElem b := by
  obtain ⟨c, hR, hL⟩ := hD
  exact isRegularElem_of_greenL (isRegularElem_of_greenR ha hR) hL

/-- The `D`-class of an element `a` in a semigroup `S`. -/
def dClass (a : S) : Set S :=
  {b : S | GreenD a b}

/-- A `D`-class `D` is regular if it is the `D`-class of some regular element. -/
def IsRegularDClass (D : Set S) : Prop :=
  ∃ a : S, IsRegularElem a ∧ D = dClass a

end GreensRelations

section ClassDS

/-- A semigroup belongs to the class `DS` if every regular `D`-class is closed under
multiplication (i.e., forms a subsemigroup). -/
def IsDS (S : Type u) [Semigroup S] : Prop :=
  ∀ a : S, IsRegularElem a → ∀ b c : S, GreenD a b → GreenD a c → GreenD a (b * c)

variable {S : Type u} [Semigroup S]

/-- Characterization of `IsDS`. -/
theorem isDS_iff :
    IsDS S ↔ ∀ a : S, IsRegularElem a → ∀ b c : S, GreenD a b → GreenD a c → GreenD a (b * c) := by
  rfl

/-- Applying `IsDS` to two elements in the same regular `D`-class. -/
theorem IsDS.mul_mem (hDS : IsDS S) {a b c : S} (ha : IsRegularElem a)
    (hb : GreenD a b) (hc : GreenD a c) : GreenD a (b * c) :=
  hDS a ha b c hb hc

/-- Characterization of `IsDS` in terms of `IsRegularDClass`. -/
theorem isDS_iff_regularDClass_mul_mem :
    IsDS S ↔ ∀ D : Set S, IsRegularDClass D → ∀ b ∈ D, ∀ c ∈ D, b * c ∈ D := by
  constructor
  · rintro hDS D ⟨a, ha, rfl⟩ b hb c hc
    exact hDS a ha b c hb hc
  · intro h a ha b c hb hc
    exact h (dClass a) ⟨a, ha, rfl⟩ b hb c hc

end ClassDS

end Papers.arxiv_2409_06971
