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

public import Papers.arxiv_2409_06971.Semigroup

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Basic

/-! # Semilattice Decomposition of DS Semigroups, R-Trivial, and Commutative Semigroups

This module formalizes Definition 2 (`def:semilattice`), Lemma 2 (`lem:ds`), Lemma 3
(`lem:rtrivial`), and the commutative-semigroup inclusion into $\mathbf{DS}$ from Sections 2.2
and 4.1 of Fernau, Haase, Hoffmann, and Volkov, *Winning Strategies for the Synchronization Game
on Subclasses of Finite Automata* (`arXiv:2409.06971`, DOI `10.4204/EPTCS.407.6`).

## Main definitions

* `IsSemilattice`: commutative idempotent semigroups.
* `SemilatticeDecomp` (Definition 2, `def:semilattice`): decomposition of a semigroup into a
  semilattice of disjoint nonempty subsemigroups satisfying (S1)–(S3).
* `IsRTrivial`: $\mathfrak{R}$-trivial semigroups.

## Main results

* `exists_semilatticeDecomp_of_isDS` (Lemma 2, `lem:ds`): every finite semigroup in $\mathbf{DS}$
  is a semilattice of semigroups nilpotent over their kernels.
* `isDS_of_semilatticeDecomp`, `isDS_iff_exists_semilatticeDecomp`: full equivalence with
  semilattice decompositions into semigroups nilpotent over their kernels.
* `isDS_iff_pseudoidentity`: equational characterization
  `((x * y)^ω * (y * x)^ω * (x * y)^ω)^ω = (x * y)^ω` for finite semigroups in $\mathbf{DS}$.
* `regularDClass_mul_eq_left_of_isRTrivial`, `isDS_of_isRTrivial` (Lemma 3, `lem:rtrivial`).
* `isDS_of_commSemigroup`: every commutative semigroup belongs to $\mathbf{DS}$.
-/

public section

namespace Papers.arxiv_2409_06971

universe u v

/-! ### Semilattices, Semilattice Decompositions, and Lemma 2 (`lem:ds`) -/

section SemilatticeAndDS

/-- A semilattice is a commutative idempotent semigroup. -/
structure IsSemilattice (Y : Type v) [Semigroup Y] : Prop where
  /-- Commutativity law `x * y = y * x`. -/
  mul_comm : ∀ x y : Y, x * y = y * x
  /-- Idempotency law `x * x = x`. -/
  mul_self : ∀ x : Y, x * x = x

/-- A decomposition of a semigroup `S` as a semilattice `Y` of disjoint nonempty subsemigroups
`components y` (`y : Y`), corresponding to Definition 2 (`def:semilattice`). -/
structure SemilatticeDecomp (S : Type u) [Semigroup S] (Y : Type v) [Semigroup Y] where
  /-- The indexing semigroup `Y` is a semilattice. -/
  isSemilattice : IsSemilattice Y
  /-- (S2) Each `components y` is a subsemigroup of `S`. -/
  components : Y → Subsemigroup S
  /-- Each component semigroup is nonempty. -/
  nonempty : ∀ y : Y, (components y : Set S).Nonempty
  /-- The components are pairwise disjoint. -/
  pairwise_disjoint : Pairwise fun y z ↦ Disjoint (components y : Set S) (components z : Set S)
  /-- (S1) `S` is the union of all components. -/
  cover : ∀ s : S, ∃ y : Y, s ∈ components y
  /-- (S3) Products of elements in `components y` and `components z` lie in `components (y * z)`. -/
  mul_mem_mul : ∀ {y z : Y} {s t : S}, s ∈ components y → t ∈ components z →
    s * t ∈ components (y * z)

variable {S : Type u} [Semigroup S]

/-- The indexing semilattice `Y` of a semilattice decomposition of a finite semigroup is finite. -/
theorem SemilatticeDecomp.finite_index {Y : Type v} [Semigroup Y] [Finite S]
    (D : SemilatticeDecomp S Y) : Finite Y := by
  let pick : Y → S := fun y ↦ Classical.choose (D.nonempty y)
  have hpick : ∀ y : Y, pick y ∈ D.components y := fun y ↦ Classical.choose_spec (D.nonempty y)
  have hinj : Function.Injective pick := by
    intro y z hyz
    by_contra hne
    have hdisj := D.pairwise_disjoint hne
    exact Set.disjoint_left.mp hdisj (hpick y) (hyz ▸ hpick z)
  exact Finite.of_injective pick hinj

/-- The indexing semilattice `Y` is nonempty whenever `S` is nonempty. -/
theorem SemilatticeDecomp.nonempty_index {Y : Type v} [Semigroup Y] [Nonempty S]
    (D : SemilatticeDecomp S Y) : Nonempty Y := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨y, _⟩ := D.cover s
  exact ⟨y⟩

/-- The unique index `y : Y` of an element `s : S` in a semilattice decomposition. -/
noncomputable def SemilatticeDecomp.indexOf {Y : Type v} [Semigroup Y]
    (D : SemilatticeDecomp S Y) (s : S) : Y :=
  Classical.choose (D.cover s)

/-- Every element belongs to the component of its index. -/
theorem SemilatticeDecomp.mem_component_indexOf {Y : Type v} [Semigroup Y]
    (D : SemilatticeDecomp S Y) (s : S) : s ∈ D.components (D.indexOf s) :=
  Classical.choose_spec (D.cover s)

/-- Uniqueness of the component containing `s`. -/
theorem SemilatticeDecomp.indexOf_eq_of_mem {Y : Type v} [Semigroup Y]
    (D : SemilatticeDecomp S Y) {s : S} {y : Y} (hs : s ∈ D.components y) :
    D.indexOf s = y := by
  by_contra hne
  exact Set.disjoint_left.mp (D.pairwise_disjoint hne) (D.mem_component_indexOf s) hs

/-- The index map of a semilattice decomposition is a semigroup homomorphism. -/
theorem SemilatticeDecomp.indexOf_mul {Y : Type v} [Semigroup Y]
    (D : SemilatticeDecomp S Y) (s t : S) :
    D.indexOf (s * t) = D.indexOf s * D.indexOf t :=
  D.indexOf_eq_of_mem (D.mul_mem_mul (D.mem_component_indexOf s) (D.mem_component_indexOf t))

/-- Key property of finite semigroups in `DS`: if an idempotent `e` satisfies `e ≤_J x` and
`e ≤_J y`, then `e ≤_J x * y`. -/
theorem idempotent_greenJLe_mul_of_isDS [Finite S] (hDS : IsDS S) {e x y : S}
    (he : IsIdempotentElem e) (hx : GreenJLe e x) (hy : GreenJLe e y) :
    GreenJLe e (x * y) := by
  obtain ⟨u, v, huv⟩ := greenJLe_iff.mp hx
  obtain ⟨p, q, hpq⟩ := greenJLe_iff.mp hy
  obtain ⟨eu, heu⟩ := coe_mul_withOne_exists e u
  obtain ⟨qe, hqe⟩ := withOne_mul_coe_exists q e
  let e₁ : S := eu * x
  let e₂ : S := y * qe
  have he₁_eq : (e₁ : WithOne S) = (e : WithOne S) * u * x := by
    simp [e₁, WithOne.coe_mul, heu]
  have he₂_eq : (e₂ : WithOne S) = (y : WithOne S) * q * e := by
    simp [e₂, WithOne.coe_mul, hqe, mul_assoc]
  have he₁J : GreenJ e e₁ := by
    rw [greenJ_iff_greenJLe, greenJLe_iff, greenJLe_iff]
    refine ⟨⟨1, v, ?_⟩, ⟨1, u * x, ?_⟩⟩
    · calc
        (e : WithOne S) = e * e := by rw [← WithOne.coe_mul, he.eq]
        _ = e * (u * x * v) := by rw [huv]
        _ = 1 * ((e : WithOne S) * u * x) * v := by simp only [one_mul, mul_assoc]
        _ = 1 * e₁ * v := by rw [← he₁_eq]
    · simp only [one_mul, he₁_eq, mul_assoc]
  have he₂J : GreenJ e e₂ := by
    rw [greenJ_iff_greenJLe, greenJLe_iff, greenJLe_iff]
    refine ⟨⟨p, 1, ?_⟩, ⟨y * q, 1, ?_⟩⟩
    · calc
        (e : WithOne S) = e * e := by rw [← WithOne.coe_mul, he.eq]
        _ = (p * y * q) * e := by rw [hpq]
        _ = p * ((y : WithOne S) * q * e) * 1 := by simp only [mul_one, mul_assoc]
        _ = p * e₂ * 1 := by rw [← he₂_eq]
    · simp only [mul_one, he₂_eq, mul_assoc]
  have hprodD : GreenD e (e₁ * e₂) :=
    hDS.mul_mem (isRegularElem_of_isIdempotentElem he)
      (greenJ_iff_greenD.mp he₁J) (greenJ_iff_greenD.mp he₂J)
  have hprodJ : GreenJLe e (e₁ * e₂) := (greenJ_iff_greenJLe.mp (greenJ_of_greenD hprodD)).1
  refine greenJLe_trans hprodJ (greenJLe_iff.mpr ⟨eu, qe, ?_⟩)
  simp only [e₁, e₂, WithOne.coe_mul, mul_assoc]

private theorem idempotent_greenJLe_posPow_of_isDS [Finite S] (hDS : IsDS S) {e a : S}
    (he : IsIdempotentElem e) (ha : GreenJLe e a) (n : ℕ) :
    GreenJLe e (posPow a n) := by
  induction n with
  | zero => rw [posPow_zero]; exact ha
  | succ n ih => rw [posPow_succ]; exact idempotent_greenJLe_mul_of_isDS hDS he ih ha

private theorem idempotent_greenJLe_idempotentPow_iff [Finite S] (hDS : IsDS S) {e a : S}
    (he : IsIdempotentElem e) :
    GreenJLe e (idempotentPow a) ↔ GreenJLe e a := by
  obtain ⟨n, hn⟩ := exists_posPow_eq_idempotentPow a
  constructor
  · intro h
    rw [← hn] at h
    exact greenJLe_trans h (greenJLe_posPow a n)
  · intro h
    rw [← hn]
    exact idempotent_greenJLe_posPow_of_isDS hDS he h n

private theorem idempotentPow_mul_greenJLe_left [Finite S] (hDS : IsDS S) (a b : S) :
    GreenJLe (idempotentPow (a * b)) (idempotentPow a) := by
  rw [idempotent_greenJLe_idempotentPow_iff hDS (isIdempotentElem_idempotentPow _)]
  obtain ⟨n, hn⟩ := exists_posPow_eq_idempotentPow (a * b)
  rw [← hn]
  exact greenJLe_trans (greenJLe_posPow (a * b) n) (greenJLe_mul_left a b)

private theorem idempotentPow_mul_greenJLe_right [Finite S] (hDS : IsDS S) (a b : S) :
    GreenJLe (idempotentPow (a * b)) (idempotentPow b) := by
  rw [idempotent_greenJLe_idempotentPow_iff hDS (isIdempotentElem_idempotentPow _)]
  obtain ⟨n, hn⟩ := exists_posPow_eq_idempotentPow (a * b)
  rw [← hn]
  exact greenJLe_trans (greenJLe_posPow (a * b) n) (greenJLe_mul_right a b)

private theorem idempotentPow_greenJLe_mul [Finite S] (hDS : IsDS S) {c a b : S}
    (ha : GreenJLe (idempotentPow c) (idempotentPow a))
    (hb : GreenJLe (idempotentPow c) (idempotentPow b)) :
    GreenJLe (idempotentPow c) (idempotentPow (a * b)) := by
  have hc := isIdempotentElem_idempotentPow c
  rw [idempotent_greenJLe_idempotentPow_iff hDS hc] at ha hb ⊢
  exact idempotent_greenJLe_mul_of_isDS hDS hc ha hb

private def dsSetoid [Finite S] : Setoid S where
  r a b := GreenJ (idempotentPow a) (idempotentPow b)
  iseqv :=
    ⟨fun _ ↦ greenJ_refl _, fun h ↦ greenJ_symm h, fun h1 h2 ↦ greenJ_trans h1 h2⟩

private theorem ds_rel_mul [Finite S] (hDS : IsDS S) {a₁ a₂ b₁ b₂ : S}
    (ha : GreenJ (idempotentPow a₁) (idempotentPow a₂))
    (hb : GreenJ (idempotentPow b₁) (idempotentPow b₂)) :
    GreenJ (idempotentPow (a₁ * b₁)) (idempotentPow (a₂ * b₂)) := by
  rw [greenJ_iff_greenJLe] at ha hb ⊢
  constructor
  · exact idempotentPow_greenJLe_mul hDS
      (greenJLe_trans (idempotentPow_mul_greenJLe_left hDS a₁ b₁) ha.1)
      (greenJLe_trans (idempotentPow_mul_greenJLe_right hDS a₁ b₁) hb.1)
  · exact idempotentPow_greenJLe_mul hDS
      (greenJLe_trans (idempotentPow_mul_greenJLe_left hDS a₂ b₂) ha.2)
      (greenJLe_trans (idempotentPow_mul_greenJLe_right hDS a₂ b₂) hb.2)

private theorem coe_posPow_subsemigroup (T : Subsemigroup S)
    (x : T) (n : ℕ) : (posPow x n).1 = posPow x.1 n := by
  induction n with
  | zero => rw [posPow_zero, posPow_zero]
  | succ n ih =>
    rw [posPow_succ, posPow_succ, ← ih]
    rfl

private theorem ds_component_isNilpotentOverKernel [Finite S] (hDS : IsDS S)
    (T : Subsemigroup S) (e₀ : S) (he₀ : IsIdempotentElem e₀)
    (hT : ∀ s : S, s ∈ T ↔ GreenJ (idempotentPow s) e₀) :
    IsNilpotentOverKernel T := by
  let _ : Fintype T := Fintype.ofFinite T
  have hD_sub : ∀ d : S, GreenJ d e₀ → d ∈ T := by
    intro d hd
    rw [hT]
    have hde : GreenD e₀ d := greenJ_iff_greenD.mp (greenJ_symm hd)
    have hpowD : ∀ n : ℕ, GreenD e₀ (posPow d n) := by
      intro n
      induction n with
      | zero => rw [posPow_zero]; exact hde
      | succ n ih =>
        rw [posPow_succ]
        exact hDS.mul_mem (isRegularElem_of_isIdempotentElem he₀) ih hde
    obtain ⟨n, hn⟩ := exists_posPow_eq_idempotentPow d
    rw [← hn]
    exact greenJ_symm (greenJ_of_greenD (hpowD n))
  let K : Set T := {x : T | GreenJ x.1 e₀}
  have he₀T : e₀ ∈ T := hD_sub e₀ (greenJ_refl e₀)
  have hK_ideal : IsSemigroupIdeal K := by
    refine ⟨⟨⟨e₀, he₀T⟩, greenJ_refl e₀⟩, ?_, ?_⟩
    · intro s x hx
      have hsxT : s.1 * x.1 ∈ T := T.mul_mem s.2 x.2
      have hω : GreenJ (idempotentPow (s.1 * x.1)) e₀ := (hT _).mp hsxT
      obtain ⟨n, hn⟩ := exists_posPow_eq_idempotentPow (s.1 * x.1)
      have hle : GreenJLe e₀ (s.1 * x.1) := by
        refine greenJLe_trans (greenJ_iff_greenJLe.mp hω).2 ?_
        rw [← hn]
        exact greenJLe_posPow _ n
      exact greenJ_iff_greenJLe.mpr
        ⟨greenJLe_trans (greenJLe_mul_right s.1 x.1) (greenJ_iff_greenJLe.mp hx).1, hle⟩
    · intro s x hx
      have hxsT : x.1 * s.1 ∈ T := T.mul_mem x.2 s.2
      have hω : GreenJ (idempotentPow (x.1 * s.1)) e₀ := (hT _).mp hxsT
      obtain ⟨n, hn⟩ := exists_posPow_eq_idempotentPow (x.1 * s.1)
      have hle : GreenJLe e₀ (x.1 * s.1) := by
        refine greenJLe_trans (greenJ_iff_greenJLe.mp hω).2 ?_
        rw [← hn]
        exact greenJLe_posPow _ n
      exact greenJ_iff_greenJLe.mpr
        ⟨greenJLe_trans (greenJLe_mul_left x.1 s.1) (greenJ_iff_greenJLe.mp hx).1, hle⟩
  have hK_min : ∀ I : Set T, IsSemigroupIdeal I → K ⊆ I := by
    intro I hI d hd
    obtain ⟨x, hxI⟩ := hI.nonempty
    obtain ⟨n, hn⟩ := exists_posPow_eq_idempotentPow x.1
    have hxω_memT : idempotentPow x.1 ∈ T := (hT _).mpr (by
      rw [idempotentPow_eq_of_isIdempotentElem (isIdempotentElem_idempotentPow x.1)]
      exact (hT _).mp x.2)
    have hxω_mem : (⟨idempotentPow x.1, hxω_memT⟩ : T) ∈ I := by
      have hpowI : posPow x n ∈ I := hI.posPow_mem hxI n
      have hval : (posPow x n).1 = idempotentPow x.1 := by
        rw [coe_posPow_subsemigroup T x n, hn]
      have heq : (⟨idempotentPow x.1, hxω_memT⟩ : T) = posPow x n := Subtype.ext hval.symm
      rw [heq]
      exact hpowI
    have hxωJ : GreenJ (idempotentPow x.1) e₀ := (hT _).mp x.2
    have hdxωJ : GreenJ d.1 (idempotentPow x.1) := greenJ_trans hd (greenJ_symm hxωJ)
    obtain ⟨u, v, huv⟩ := greenJLe_iff.mp (greenJ_iff_greenJLe.mp hdxωJ).1
    have hd_reg : IsRegularElem d.1 :=
      isRegularElem_of_greenD (isRegularElem_of_isIdempotentElem he₀)
        (greenJ_iff_greenD.mp (greenJ_symm hd))
    obtain ⟨r, hr⟩ := isRegularElem_iff.mp hd_reg
    let fL : S := d.1 * r
    let fR : S := r * d.1
    obtain ⟨fLu, hfLu⟩ := coe_mul_withOne_exists fL u
    obtain ⟨vfR, hvfR⟩ := withOne_mul_coe_exists v fR
    let xω : S := idempotentPow x.1
    let a₁ : S := fLu * xω
    let a₂ : S := xω * vfR
    have hxω_id : WithOne.coe xω * WithOne.coe xω = WithOne.coe xω := by
      rw [← WithOne.coe_mul, (isIdempotentElem_idempotentPow x.1).eq]
    have hd_fac : WithOne.coe d.1 = WithOne.coe a₁ * WithOne.coe xω * WithOne.coe a₂ := by
      have hfLd : fL * d.1 = d.1 := hr
      have hdfR : d.1 * fR = d.1 := by simp [fR, ← mul_assoc, hr]
      calc
        WithOne.coe d.1 = WithOne.coe (fL * d.1 * fR) := by rw [hfLd, hdfR]
        _ = WithOne.coe fL * (u * WithOne.coe xω * v) * WithOne.coe fR := by
          simp [WithOne.coe_mul, huv, xω]
        _ = (WithOne.coe fL * u) * (WithOne.coe xω * WithOne.coe xω * WithOne.coe xω) *
              (v * WithOne.coe fR) := by
          rw [hxω_id, hxω_id]; simp only [mul_assoc]
        _ = WithOne.coe a₁ * WithOne.coe xω * WithOne.coe a₂ := by
          simp only [a₁, a₂, WithOne.coe_mul, hfLu, hvfR, mul_assoc]
    have ha₁_mem : a₁ ∈ T := by
      apply hD_sub
      rw [greenJ_iff_greenJLe]
      refine ⟨greenJLe_trans (greenJLe_mul_right fLu xω) (greenJ_iff_greenJLe.mp hxωJ).1, ?_⟩
      refine greenJLe_trans (greenJ_iff_greenJLe.mp hd).2
        (greenJLe_iff.mpr ⟨1, WithOne.coe xω * WithOne.coe a₂, ?_⟩)
      simpa [mul_assoc] using hd_fac
    have ha₂_mem : a₂ ∈ T := by
      apply hD_sub
      rw [greenJ_iff_greenJLe]
      refine ⟨greenJLe_trans (greenJLe_mul_left xω vfR) (greenJ_iff_greenJLe.mp hxωJ).1, ?_⟩
      refine greenJLe_trans (greenJ_iff_greenJLe.mp hd).2
        (greenJLe_iff.mpr ⟨WithOne.coe a₁ * WithOne.coe xω, 1, ?_⟩)
      simpa [mul_assoc] using hd_fac
    have hd_eq : d = (⟨a₁, ha₁_mem⟩ : T) * ⟨xω, hxω_memT⟩ * ⟨a₂, ha₂_mem⟩ := by
      apply Subtype.ext
      apply WithOne.coe_injective
      simpa [WithOne.coe_mul] using hd_fac
    rw [hd_eq]
    exact hI.mul_mem_right _ _ (hI.mul_mem_left _ _ hxω_mem)
  have hKer : K = semigroupKernel T := eq_semigroupKernel_of_isSemigroupIdeal hK_ideal hK_min
  rw [isNilpotentOverKernel_iff]
  refine ⟨Fintype.card T + 1, isNilpotentOverKernelAt_iff.mpr ⟨Nat.succ_pos _, ?_⟩⟩
  intro a l hlen
  rw [← hKer]
  have hl : l.length = Fintype.card T := by omega
  let p : Fin (l.length + 1) → T := fun k ↦ semigroupProd a (l.take k.1)
  have hlt_card : Fintype.card T < Fintype.card (Fin (l.length + 1)) := by
    simp [hl]
  obtain ⟨i, j, hij, hpij⟩ := Fintype.exists_ne_map_eq_of_card_lt p hlt_card
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hpij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (fun h ↦ hij (Fin.ext h.symm)))
  have htake_split : l.take j.1 = l.take i.1 ++ (l.drop i.1).take (j.1 - i.1) := by
    rw [← List.take_append_drop i.1 (l.take j.1)]
    rw [List.take_take, Nat.min_eq_left hlt.le, List.drop_take]
  have hj_le : j.1 ≤ l.length := Nat.lt_succ_iff.mp j.2
  have hmid_ne : (l.drop i.1).take (j.1 - i.1) ≠ [] := by
    intro hnil
    have hlen_mid : ((l.drop i.1).take (j.1 - i.1)).length = j.1 - i.1 := by
      rw [List.length_take, List.length_drop]
      omega
    rw [hnil] at hlen_mid
    simp only [List.length_nil] at hlen_mid
    omega
  obtain ⟨b, rest, hmid⟩ := List.exists_cons_of_ne_nil hmid_ne
  let w : T := semigroupProd b rest
  have hpi_eq : p i = p i * w := by
    have h1 : p j = p i * w := by
      change semigroupProd a (l.take j.1) = semigroupProd a (l.take i.1) * semigroupProd b rest
      rw [htake_split, hmid, semigroupProd_append_cons]
    exact hpij.trans h1
  have hpi_pow : ∀ k : ℕ, p i = p i * posPow w k := by
    intro k
    induction k with
    | zero => rw [posPow_zero]; exact hpi_eq
    | succ k ih =>
      rw [posPow_succ, ← mul_assoc, ← ih]
      exact hpi_eq
  obtain ⟨n, hn⟩ := exists_posPow_eq_idempotentPow w.1
  have hwωK : posPow w n ∈ K := by
    change GreenJ (posPow w n).1 e₀
    have hval : (posPow w n).1 = idempotentPow w.1 := by
      rw [coe_posPow_subsemigroup T w n, hn]
    rw [hval]
    exact (hT _).mp w.2
  have hpiK : p i ∈ K := by
    rw [hpi_pow n]
    exact hK_ideal.mul_mem_left (p i) (posPow w n) hwωK
  have hdrop_ne : l.drop i.1 ≠ [] := by
    intro hnil
    have : l.length ≤ i.1 := List.drop_eq_nil_iff.mp hnil
    omega
  obtain ⟨c, tail, hdrop⟩ := List.exists_cons_of_ne_nil hdrop_ne
  have hfull : semigroupProd a l = p i * semigroupProd c tail := by
    change semigroupProd a l = semigroupProd a (l.take i.1) * semigroupProd c tail
    rw [← semigroupProd_append_cons, ← hdrop, List.take_append_drop]
  rw [hfull]
  exact hK_ideal.mul_mem_right _ _ hpiK

/-- **Lemma 2 (`lem:ds`)**: Every finite semigroup in `DS` is a semilattice of semigroups
nilpotent over their kernels. -/
theorem exists_semilatticeDecomp_of_isDS [Finite S] (hDS : IsDS S) :
    ∃ (Y : Type u) (_ : Semigroup Y) (D : SemilatticeDecomp S Y),
      ∀ y : Y, IsNilpotentOverKernel (D.components y) := by
  let _ : Setoid S := dsSetoid
  let Y := Quotient (dsSetoid (S := S))
  let mulY : Y → Y → Y :=
    Quotient.lift₂ (fun a b ↦ Quotient.mk dsSetoid (a * b)) (fun _ _ _ _ ha hb ↦
      Quotient.sound (ds_rel_mul hDS ha hb))
  let instSemigroupY : Semigroup Y :=
    { mul := mulY
      mul_assoc := fun x y z ↦ by
        induction x using Quotient.ind with
        | _ a =>
          induction y using Quotient.ind with
          | _ b =>
            induction z using Quotient.ind with
            | _ c =>
              exact Quotient.sound (by
                change GreenJ (idempotentPow (a * b * c)) (idempotentPow (a * (b * c)))
                rw [mul_assoc]
                exact greenJ_refl _) }
  have hY_semi : IsSemilattice Y := by
    refine ⟨?_, ?_⟩
    · intro x y
      induction x using Quotient.ind with
      | _ a =>
        induction y using Quotient.ind with
        | _ b =>
          apply Quotient.sound
          change GreenJ (idempotentPow (a * b)) (idempotentPow (b * a))
          rw [greenJ_iff_greenJLe]
          constructor
          · exact idempotentPow_greenJLe_mul hDS
              (idempotentPow_mul_greenJLe_right hDS a b)
              (idempotentPow_mul_greenJLe_left hDS a b)
          · exact idempotentPow_greenJLe_mul hDS
              (idempotentPow_mul_greenJLe_right hDS b a)
              (idempotentPow_mul_greenJLe_left hDS b a)
    · intro x
      induction x using Quotient.ind with
      | _ a =>
        apply Quotient.sound
        change GreenJ (idempotentPow (a * a)) (idempotentPow a)
        rw [greenJ_iff_greenJLe]
        constructor
        · exact idempotentPow_mul_greenJLe_left hDS a a
        · exact idempotentPow_greenJLe_mul hDS (greenJLe_refl _) (greenJLe_refl _)
  let comp : Y → Subsemigroup S := fun y ↦
    { carrier := {s : S | Quotient.mk dsSetoid s = y}
      mul_mem' := fun {s t} hs ht ↦ by
        change Quotient.mk dsSetoid (s * t) = y
        have hmul_eq : Quotient.mk dsSetoid (s * t) =
            Quotient.mk dsSetoid s * Quotient.mk dsSetoid t := rfl
        rw [hmul_eq, hs, ht, hY_semi.mul_self y] }
  let D : SemilatticeDecomp S Y :=
    { isSemilattice := hY_semi
      components := comp
      nonempty := fun y ↦ by
        induction y using Quotient.ind with
        | _ a => exact ⟨a, rfl⟩
      pairwise_disjoint := fun y z hyz ↦
        Set.disjoint_left.mpr (fun s hs₁ hs₂ ↦ hyz (hs₁.symm.trans hs₂))
      cover := fun s ↦ ⟨Quotient.mk dsSetoid s, rfl⟩
      mul_mem_mul := fun {y z s t} hs ht ↦ by
        change Quotient.mk dsSetoid (s * t) = y * z
        have hmul_eq : Quotient.mk dsSetoid (s * t) =
            Quotient.mk dsSetoid s * Quotient.mk dsSetoid t := rfl
        rw [hmul_eq, hs, ht] }
  refine ⟨Y, instSemigroupY, D, fun y ↦ ?_⟩
  induction y using Quotient.ind with
  | _ a =>
    refine ds_component_isNilpotentOverKernel hDS (comp (Quotient.mk dsSetoid a))
      (idempotentPow a) (isIdempotentElem_idempotentPow a) (fun s ↦ ?_)
    change Quotient.mk dsSetoid s = Quotient.mk dsSetoid a ↔
      GreenJ (idempotentPow s) (idempotentPow a)
    exact Quotient.eq

/-- Converse to Lemma 2: every finite semigroup that decomposes as a semilattice of semigroups
nilpotent over their kernels lies in `DS`. -/
theorem isDS_of_semilatticeDecomp {Y : Type v} [Semigroup Y] [Finite S]
    (D : SemilatticeDecomp S Y) (hnil : ∀ y : Y, IsNilpotentOverKernel (D.components y)) :
    IsDS S := by
  have hY_comm := D.isSemilattice.mul_comm
  have hY_idem := D.isSemilattice.mul_self
  have hidx_le : ∀ {a b : S}, GreenJLe a b → D.indexOf a * D.indexOf b = D.indexOf a := by
    intro a b hab
    obtain ⟨u, v, huv⟩ := greenJLe_iff.mp hab
    have stepL : ∀ (w : WithOne S) (x : S) (c : S),
        (c : WithOne S) = w * (x : WithOne S) → D.indexOf c * D.indexOf x = D.indexOf c := by
      intro w x c hc
      cases w using WithOne.cases_on with
      | one =>
        have hcx : c = x := WithOne.coe_injective (by simpa using hc)
        rw [hcx, hY_idem]
      | coe w' =>
        have hcx : c = w' * x := WithOne.coe_injective (by simpa [WithOne.coe_mul] using hc)
        rw [hcx, D.indexOf_mul, mul_assoc, hY_idem]
    have stepR : ∀ (x : S) (w : WithOne S) (c : S),
        (c : WithOne S) = (x : WithOne S) * w → D.indexOf c * D.indexOf x = D.indexOf c := by
      intro x w c hc
      cases w using WithOne.cases_on with
      | one =>
        have hcx : c = x := WithOne.coe_injective (by simpa using hc)
        rw [hcx, hY_idem]
      | coe w' =>
        have hcx : c = x * w' := WithOne.coe_injective (by simpa [WithOne.coe_mul] using hc)
        rw [hcx, D.indexOf_mul, hY_comm (D.indexOf x) (D.indexOf w'), mul_assoc, hY_idem]
    obtain ⟨ub, hub⟩ := withOne_mul_coe_exists u b
    have h1 : D.indexOf ub * D.indexOf b = D.indexOf ub := stepL u b ub hub
    have h2 : D.indexOf a * D.indexOf ub = D.indexOf a := stepR ub v a (by rw [huv, ← hub])
    calc
      D.indexOf a * D.indexOf b = (D.indexOf a * D.indexOf ub) * D.indexOf b := by rw [h2]
      _ = D.indexOf a * (D.indexOf ub * D.indexOf b) := by rw [mul_assoc]
      _ = D.indexOf a * D.indexOf ub := by rw [h1]
      _ = D.indexOf a := h2
  have hidx_eq : ∀ {a b : S}, GreenJ a b → D.indexOf a = D.indexOf b := by
    intro a b hab
    have h1 := hidx_le (greenJ_iff_greenJLe.mp hab).1
    have h2 := hidx_le (greenJ_iff_greenJLe.mp hab).2
    rw [hY_comm] at h2
    exact h1.symm.trans h2
  rw [isDS_iff]
  intro a ha b c hab hac
  set y := D.indexOf a
  have ha_mem : a ∈ D.components y := D.mem_component_indexOf a
  have hb_mem : b ∈ D.components y := by
    have : D.indexOf b = y := (hidx_eq (greenJ_of_greenD hab)).symm
    rw [← this]
    exact D.mem_component_indexOf b
  have hc_mem : c ∈ D.components y := by
    have : D.indexOf c = y := (hidx_eq (greenJ_of_greenD hac)).symm
    rw [← this]
    exact D.mem_component_indexOf c
  obtain ⟨m, hm⟩ := isNilpotentOverKernel_iff.mp (hnil y)
  obtain ⟨hmpos, hnil_m⟩ := isNilpotentOverKernelAt_iff.mp hm
  have hmem_ker : ∀ d : S, IsRegularElem d → (hdy : d ∈ D.components y) →
      (⟨d, hdy⟩ : D.components y) ∈ semigroupKernel (D.components y) := by
    intro d hd hdy
    obtain ⟨r, hr⟩ := isRegularElem_iff.mp hd
    have hdr_J : GreenJ (d * r) d :=
      greenJ_iff_greenJLe.mpr
        ⟨greenJLe_mul_left d r, greenJLe_iff.mpr ⟨1, d, by simp [← WithOne.coe_mul, hr]⟩⟩
    have hdr_mem : d * r ∈ D.components y := by
      have hidx_d : D.indexOf d = y := D.indexOf_eq_of_mem hdy
      have hidx_dr : D.indexOf (d * r) = y := (hidx_eq hdr_J).trans hidx_d
      rw [← hidx_dr]
      exact D.mem_component_indexOf (d * r)
    have hpow_d : ∀ k : ℕ, semigroupProd (⟨d * r, hdr_mem⟩ : D.components y)
        (List.replicate k ⟨d * r, hdr_mem⟩ ++ [⟨d, hdy⟩]) = ⟨d, hdy⟩ := by
      intro k
      induction k with
      | zero =>
        apply Subtype.ext
        simpa [semigroupProd_cons, semigroupProd_nil] using hr
      | succ k ih =>
        rw [List.replicate_succ, List.cons_append, semigroupProd_cons]
        have hpair : (⟨d * r, hdr_mem⟩ : D.components y) * ⟨d * r, hdr_mem⟩ =
            ⟨d * r, hdr_mem⟩ := by
          apply Subtype.ext
          change (d * r) * (d * r) = d * r
          rw [← mul_assoc, hr]
        rw [hpair]
        exact ih
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hmpos) with rfl | hgt
    · simpa [semigroupProd_nil] using hnil_m ⟨d, hdy⟩ [] rfl
    · let drT : D.components y := ⟨d * r, hdr_mem⟩
      let dT : D.components y := ⟨d, hdy⟩
      have hlen : (List.replicate (m - 2) drT ++ [dT]).length + 1 = m := by
        simp only [List.length_append, List.length_replicate, List.length_singleton]
        omega
      rw [← hpow_d (m - 2)]
      exact hnil_m drT (List.replicate (m - 2) drT ++ [dT]) hlen
  have hbc_mem : b * c ∈ D.components y := (D.components y).mul_mem hb_mem hc_mem
  have hb_ker : (⟨b, hb_mem⟩ : D.components y) ∈ semigroupKernel (D.components y) :=
    hmem_ker b (isRegularElem_of_greenD ha hab) hb_mem
  have ha_ker : (⟨a, ha_mem⟩ : D.components y) ∈ semigroupKernel (D.components y) :=
    hmem_ker a ha ha_mem
  have hbc_ker : (⟨b * c, hbc_mem⟩ : D.components y) ∈ semigroupKernel (D.components y) := by
    have : Nonempty (D.components y) := ⟨⟨a, ha_mem⟩⟩
    have hI : IsSemigroupIdeal (semigroupKernel (D.components y)) :=
      isSemigroupIdeal_semigroupKernel
    exact hI.mul_mem_right ⟨c, hc_mem⟩ ⟨b, hb_mem⟩ hb_ker
  have hsimple : ∀ x z : D.components y,
      x ∈ semigroupKernel (D.components y) → z ∈ semigroupKernel (D.components y) →
      GreenJ x.1 z.1 := by
    intro x z hx hz
    have hside : ∀ u v : D.components y,
        u ∈ semigroupKernel (D.components y) → v ∈ semigroupKernel (D.components y) →
        GreenJLe u.1 v.1 := by
      intro u v hu hv
      let Iv : Set (D.components y) := {w : D.components y | ∃ p q : D.components y, w = p * v * q}
      have hIv : IsSemigroupIdeal Iv := by
        refine ⟨⟨v * v * v, v, v, rfl⟩, ?_, ?_⟩
        · rintro s _ ⟨p, q, rfl⟩
          exact ⟨s * p, q, by simp only [mul_assoc]⟩
        · rintro s _ ⟨p, q, rfl⟩
          exact ⟨p, q * s, by simp only [mul_assoc]⟩
      obtain ⟨p, q, hpq⟩ := semigroupKernel_subset_of_isSemigroupIdeal hIv hu
      exact greenJLe_iff.mpr ⟨p.1, q.1, by simp [hpq, WithOne.coe_mul]⟩
    exact greenJ_iff_greenJLe.mpr ⟨hside x z hx hz, hside z x hz hx⟩
  exact greenJ_iff_greenD.mp (hsimple ⟨a, ha_mem⟩ ⟨b * c, hbc_mem⟩ ha_ker hbc_ker)

/-- Full finite Shevrin characterization: a finite semigroup belongs to `DS` if and only if it is
a semilattice of semigroups nilpotent over their kernels. -/
theorem isDS_iff_exists_semilatticeDecomp [Finite S] :
    IsDS S ↔
      ∃ (Y : Type u) (_ : Semigroup Y) (D : SemilatticeDecomp S Y),
        ∀ y : Y, IsNilpotentOverKernel (D.components y) :=
  ⟨exists_semilatticeDecomp_of_isDS, fun ⟨_, _, D, hnil⟩ ↦ isDS_of_semilatticeDecomp D hnil⟩

/-- Equational characterization of finite semigroups in `DS`:
`S ∈ DS ↔ ∀ x y : S, ((x * y)^ω * (y * x)^ω * (x * y)^ω)^ω = (x * y)^ω`. -/
theorem isDS_iff_pseudoidentity [Finite S] :
    IsDS S ↔
      ∀ x y : S,
        idempotentPow (idempotentPow (x * y) * idempotentPow (y * x) * idempotentPow (x * y)) =
          idempotentPow (x * y) := by
  constructor
  · intro hDS x y
    set e := idempotentPow (x * y)
    set f := idempotentPow (y * x)
    have he : IsIdempotentElem e := isIdempotentElem_idempotentPow (x * y)
    have hf : IsIdempotentElem f := isIdempotentElem_idempotentPow (y * x)
    obtain ⟨n₁, hn₁⟩ := exists_posPow_eq_idempotentPow (x * y)
    obtain ⟨n₂, hn₂⟩ := exists_posPow_eq_idempotentPow (y * x)
    have hef_le : GreenJLe e f := by
      have he_le : GreenJLe e (y * x) := by
        have he_eq : e = posPow (x * y) n₁ * posPow (x * y) n₁ := by
          rw [hn₁, he.eq]
        have hfac : WithOne.coe (posPow (x * y) n₁ * posPow (x * y) n₁) =
            (WithOne.coe (x * y)) ^ n₁ * x * WithOne.coe (y * x) *
              (y * (WithOne.coe (x * y)) ^ n₁) := by
          rw [WithOne.coe_mul, coe_posPow]
          conv_lhs => arg 1; rw [pow_succ]
          conv_lhs => arg 2; rw [pow_succ']
          simp only [WithOne.coe_mul, mul_assoc]
        refine greenJLe_iff.mpr ⟨(WithOne.coe (x * y)) ^ n₁ * x, y * (WithOne.coe (x * y)) ^ n₁, ?_⟩
        rw [he_eq]
        simpa [mul_assoc] using hfac
      exact (idempotent_greenJLe_idempotentPow_iff hDS he).mpr he_le
    have hfe_le : GreenJLe f e := by
      have hf_le : GreenJLe f (x * y) := by
        have hf_eq : f = posPow (y * x) n₂ * posPow (y * x) n₂ := by
          rw [hn₂, hf.eq]
        have hfac : WithOne.coe (posPow (y * x) n₂ * posPow (y * x) n₂) =
            (WithOne.coe (y * x)) ^ n₂ * y * WithOne.coe (x * y) *
              (x * (WithOne.coe (y * x)) ^ n₂) := by
          rw [WithOne.coe_mul, coe_posPow]
          conv_lhs => arg 1; rw [pow_succ]
          conv_lhs => arg 2; rw [pow_succ']
          simp only [WithOne.coe_mul, mul_assoc]
        refine greenJLe_iff.mpr ⟨(WithOne.coe (y * x)) ^ n₂ * y, x * (WithOne.coe (y * x)) ^ n₂, ?_⟩
        rw [hf_eq]
        simpa [mul_assoc] using hfac
      exact (idempotent_greenJLe_idempotentPow_iff hDS hf).mpr hf_le
    have hefD : GreenD e f := greenJ_iff_greenD.mp (greenJ_iff_greenJLe.mpr ⟨hef_le, hfe_le⟩)
    have hefeD : GreenD e (e * f * e) :=
      hDS.mul_mem (isRegularElem_of_isIdempotentElem he)
        (hDS.mul_mem (isRegularElem_of_isIdempotentElem he) (greenD_refl e) hefD)
        (greenD_refl e)
    set g := idempotentPow (e * f * e) with hg_def
    have hg_powD : ∀ k : ℕ, GreenD e (posPow (e * f * e) k) := by
      intro k
      induction k with
      | zero => rw [posPow_zero]; exact hefeD
      | succ k ih =>
        rw [posPow_succ]
        exact hDS.mul_mem (isRegularElem_of_isIdempotentElem he) ih hefeD
    obtain ⟨k, hk⟩ := exists_posPow_eq_idempotentPow (e * f * e)
    rw [← hg_def] at hk
    have hgD : GreenD e g := hk ▸ hg_powD k
    have heg : e * g = g := by
      have hleft : ∀ m : ℕ, e * posPow (e * f * e) m = posPow (e * f * e) m := by
        intro m
        induction m with
        | zero => simp [← mul_assoc, he.eq]
        | succ m ih => rw [posPow_succ, ← mul_assoc, ih]
      rw [← hk, hleft]
    have hge : g * e = g := by
      have hright : ∀ m : ℕ, posPow (e * f * e) m * e = posPow (e * f * e) m := by
        intro m
        induction m with
        | zero => simp [mul_assoc, he.eq]
        | succ m _ =>
          rw [posPow_succ, mul_assoc (posPow (e * f * e) m), mul_assoc (e * f), he.eq]
      rw [← hk, hright]
    have hgR : GreenR g e :=
      greenR_of_greenRLe_greenJ (greenRLe_iff.mpr ⟨g, by rw [← WithOne.coe_mul, heg]⟩)
        (greenJ_symm (greenJ_of_greenD hgD))
    obtain ⟨u, hu⟩ := greenRLe_iff.mp (greenR_iff_greenRLe.mp hgR).2
    have hge_eq_e : g * e = e := by
      apply WithOne.coe_injective
      calc
        WithOne.coe (g * e) = (g : WithOne S) * (g * u) := by rw [WithOne.coe_mul, hu]
        _ = WithOne.coe (g * g) * u := by simp only [WithOne.coe_mul, mul_assoc]
        _ = (g : WithOne S) * u := by rw [(isIdempotentElem_idempotentPow _).eq]
        _ = e := hu.symm
    exact hge.symm.trans hge_eq_e
  · intro hid
    have hidem_prod : ∀ {e f : S}, IsIdempotentElem e → IsIdempotentElem f → GreenD e f →
        GreenD e (e * f) := by
      intro e f he hf hef
      obtain ⟨c, hR, hL⟩ := greenD_iff.mp hef
      obtain ⟨hR1, hR2⟩ := greenR_iff_greenRLe.mp hR
      obtain ⟨u, hu⟩ := greenRLe_iff.mp hR1
      obtain ⟨v, hv⟩ := greenRLe_iff.mp hR2
      obtain ⟨hL1, hL2⟩ := greenL_iff_greenLLe.mp hL
      obtain ⟨x, hx⟩ := greenLLe_iff.mp hL1
      obtain ⟨y, hy⟩ := greenLLe_iff.mp hL2
      have hec : e * c = c := by
        apply WithOne.coe_injective
        calc
          WithOne.coe (e * c) = e * (e * v) := by rw [WithOne.coe_mul, hv]
          _ = WithOne.coe (e * e) * v := by simp only [WithOne.coe_mul, mul_assoc]
          _ = e * v := by rw [he.eq]
          _ = c := hv.symm
      have hcf : c * f = c := by
        apply WithOne.coe_injective
        calc
          WithOne.coe (c * f) = (x * f) * f := by rw [WithOne.coe_mul, hx]
          _ = x * WithOne.coe (f * f) := by simp only [WithOne.coe_mul, mul_assoc]
          _ = x * f := by rw [hf.eq]
          _ = c := hx.symm
      obtain ⟨d, hd⟩ := coe_mul_withOne_exists f u
      have hd_alt : (d : WithOne S) = y * e := by
        calc
          (d : WithOne S) = f * u := hd
          _ = (y * c) * u := by rw [hy]
          _ = y * (c * u) := by rw [mul_assoc]
          _ = y * e := by rw [← hu]
      have hcd : c * d = e := by
        apply WithOne.coe_injective
        calc
          WithOne.coe (c * d) = c * (f * u) := by rw [WithOne.coe_mul, hd]
          _ = WithOne.coe (c * f) * u := by simp only [WithOne.coe_mul, mul_assoc]
          _ = c * u := by rw [hcf]
          _ = e := hu.symm
      have hdc : d * c = f := by
        apply WithOne.coe_injective
        calc
          WithOne.coe (d * c) = (y * e) * c := by rw [WithOne.coe_mul, hd_alt]
          _ = y * WithOne.coe (e * c) := by simp only [WithOne.coe_mul, mul_assoc]
          _ = y * c := by rw [hec]
          _ = f := hy.symm
      have hspec := hid c d
      rw [hcd, hdc, idempotentPow_eq_of_isIdempotentElem he,
        idempotentPow_eq_of_isIdempotentElem hf] at hspec
      obtain ⟨k, hk⟩ := exists_posPow_eq_idempotentPow (e * f * e)
      have he_le : GreenJLe e (e * f) := by
        have hstep : GreenJLe (posPow (e * f * e) k) (e * f) :=
          greenJLe_trans (greenJLe_posPow _ k) (greenJLe_mul_left (e * f) e)
        rwa [hk, hspec] at hstep
      exact greenJ_iff_greenD.mp (greenJ_iff_greenJLe.mpr ⟨he_le, greenJLe_mul_left e f⟩)
    rw [isDS_iff]
    intro a ha b c hab hac
    have hb_reg : IsRegularElem b := isRegularElem_of_greenD ha hab
    have hc_reg : IsRegularElem c := isRegularElem_of_greenD ha hac
    obtain ⟨s, hs⟩ := isRegularElem_iff.mp hb_reg
    obtain ⟨t, ht⟩ := isRegularElem_iff.mp hc_reg
    let e : S := s * b
    let f : S := c * t
    have he : IsIdempotentElem e := by
      change (s * b) * (s * b) = s * b
      rw [mul_assoc, ← mul_assoc b s b, hs]
    have hf : IsIdempotentElem f := by
      change (c * t) * (c * t) = c * t
      rw [← mul_assoc (c * t) c t, ht]
    have heL : GreenL e b := greenL_iff_greenLLe.mpr
      ⟨greenLLe_iff.mpr ⟨s, by simp [e, WithOne.coe_mul]⟩,
       greenLLe_iff.mpr ⟨b, by simp [e, ← WithOne.coe_mul, ← mul_assoc, hs]⟩⟩
    have hfR : GreenR f c := greenR_iff_greenRLe.mpr
      ⟨greenRLe_iff.mpr ⟨t, by simp [f, WithOne.coe_mul]⟩,
       greenRLe_iff.mpr ⟨c, by simp [f, ← WithOne.coe_mul, ht]⟩⟩
    have hae : GreenD a e := greenD_trans hab (greenD_symm (greenD_of_greenL heL))
    have haf : GreenD a f := greenD_trans hac (greenD_symm (greenD_of_greenR hfR))
    have hef : GreenD e (e * f) := hidem_prod he hf (greenD_trans (greenD_symm hae) haf)
    have hbcJ : GreenJ e (b * c) := by
      rw [greenJ_iff_greenJLe]
      refine ⟨?_, ?_⟩
      · refine greenJLe_trans (greenJ_iff_greenJLe.mp (greenJ_of_greenD hef)).1
          (greenJLe_iff.mpr ⟨s, t, ?_⟩)
        simp [e, f, WithOne.coe_mul, mul_assoc]
      · exact greenJLe_trans (greenJLe_mul_left b c)
          (greenJ_iff_greenJLe.mp (greenJ_of_greenD (greenD_symm (greenD_of_greenL heL)))).1
    exact greenD_trans hae (greenJ_iff_greenD.mp hbcJ)

end SemilatticeAndDS

/-! ### `R`-Trivial Semigroups (Lemma 3) and Commutative Semigroups -/

section SubclassesOfDS

/-- A semigroup is `R`-trivial if Green's relation `R` coincides with equality. -/
def IsRTrivial (S : Type u) [Semigroup S] : Prop :=
  ∀ a b : S, GreenR a b → a = b

variable {S : Type u} [Semigroup S]

/-- Characterization of `IsRTrivial`. -/
theorem isRTrivial_iff : IsRTrivial S ↔ ∀ a b : S, GreenR a b → a = b := by
  rfl

/-- **Lemma 3 (`lem:rtrivial`)**: In every `R`-trivial semigroup, regular `D`-classes are closed
under multiplication (in fact `a * b = a` for all `a, b` in the same regular `D`-class). -/
theorem regularDClass_mul_eq_left_of_isRTrivial (hR : IsRTrivial S) {d a b : S}
    (hd : IsRegularElem d) (ha : GreenD d a) (hb : GreenD d b) :
    a * b = a := by
  have hb_reg : IsRegularElem b := isRegularElem_of_greenD hd hb
  obtain ⟨t, ht⟩ := isRegularElem_iff.mp hb_reg
  have hbt_R : GreenR b (b * t) := greenR_iff_greenRLe.mpr
    ⟨greenRLe_iff.mpr ⟨b, by simp [← WithOne.coe_mul, ht]⟩,
     greenRLe_iff.mpr ⟨t, by simp [WithOne.coe_mul]⟩⟩
  have hbt : b = b * t := isRTrivial_iff.mp hR b (b * t) hbt_R
  have hbb : b * b = b := by
    calc
      b * b = (b * t) * b := by rw [← hbt]
      _ = b := ht
  have hab_D : GreenD a b := greenD_trans (greenD_symm ha) hb
  obtain ⟨c, hac, hcb⟩ := greenD_iff.mp hab_D
  have hab_L : GreenL a b := isRTrivial_iff.mp hR a c hac ▸ hcb
  rcases greenL_iff.mp hab_L with rfl | ⟨s, _, hsa, _⟩
  · exact hbb
  · rw [hsa, mul_assoc, hbb]

/-- **Lemma 3 (`lem:rtrivial`)**: Every `R`-trivial semigroup lies in `DS`. -/
theorem isDS_of_isRTrivial (hR : IsRTrivial S) : IsDS S := by
  rw [isDS_iff]
  intro d hd a b ha hb
  rw [regularDClass_mul_eq_left_of_isRTrivial hR hd ha hb]
  exact ha

/-- On any commutative semigroup, `GreenR` and `GreenL` coincide. -/
theorem greenR_iff_greenL_of_comm {M : Type u} [CommSemigroup M] {a b : M} :
    GreenR a b ↔ GreenL a b := by
  rw [greenR_iff, greenL_iff]
  simp [mul_comm]

/-- On any commutative semigroup, `GreenD` coincides with `GreenR`. -/
theorem greenD_iff_greenR_of_comm {M : Type u} [CommSemigroup M] {a b : M} :
    GreenD a b ↔ GreenR a b := by
  constructor
  · intro h
    obtain ⟨c, hR, hL⟩ := greenD_iff.mp h
    exact greenR_trans hR (greenR_iff_greenL_of_comm.mpr hL)
  · exact greenD_of_greenR

/-- In any commutative semigroup, regular `D`-classes are subsemigroups (Section 4.1). -/
theorem isDS_of_commSemigroup {M : Type u} [CommSemigroup M] : IsDS M := by
  rw [isDS_iff]
  intro d hd a b ha hb
  have ha_reg : IsRegularElem a := isRegularElem_of_greenD hd ha
  obtain ⟨s, hs⟩ := isRegularElem_iff.mp ha_reg
  have hab_R : GreenR a b :=
    greenD_iff_greenR_of_comm.mp (greenD_trans (greenD_symm ha) hb)
  obtain ⟨u, hu⟩ := greenRLe_iff.mp (greenR_iff_greenRLe.mp hab_R).2
  have hba_R : GreenR b (a * b) := by
    rw [greenR_iff_greenRLe, greenRLe_iff, greenRLe_iff]
    refine ⟨⟨s, ?_⟩, ⟨a, ?_⟩⟩
    · calc
        (b : WithOne M) = (a : WithOne M) * u := hu
        _ = WithOne.coe (a * s * a) * u := by rw [hs]
        _ = (a : WithOne M) * (s : WithOne M) * ((a : WithOne M) * u) := by
          simp only [WithOne.coe_mul, mul_assoc]
        _ = (a : WithOne M) * (s : WithOne M) * (b : WithOne M) := by rw [← hu]
        _ = WithOne.coe (a * b) * (s : WithOne M) := by
          rw [WithOne.coe_mul, mul_assoc, mul_comm (s : WithOne M) (b : WithOne M), ← mul_assoc]
    · rw [WithOne.coe_mul, mul_comm (a : WithOne M) (b : WithOne M)]
  exact greenD_trans hb (greenD_of_greenR hba_R)

end SubclassesOfDS

end Papers.arxiv_2409_06971
