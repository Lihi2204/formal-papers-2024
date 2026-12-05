module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan-Vanja Boroja, Damjana Kokol Bukovšek,
   Nik Stopar, "When does an infinite ring have a finite compressed commuting graph?",
   arXiv:2411.07358v1, https://arxiv.org/abs/2411.07358v1, DOI:
   https://doi.org/10.1142/s0219498826501483. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07358.Nonunital
public import Papers.arxiv_2411_07358.Semidirect
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Field.ULift
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Divisors
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Ring
import PaperLib.FieldTheory.Finite.SubfieldLattice

/-!
# Compressed Commuting Graphs of Finite and Infinite Fields

Compressed commuting graphs (unital and nonunital) of finite and infinite fields, together with
the realization of every complete looped graph $K^\circ_\alpha$ ($\alpha \ge 1$), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `unitalCompressedCommutingGraph_finiteField`, `compressedCommutingGraph_finiteField`:
  for a finite field $F$ of cardinality $p^n$ ($p$ prime, $n \ge 1$),
  $\Lambda^1(F) \simeq K^\circ_{d(n)}$ and $\Lambda(F) \simeq K^\circ_{d(n)+1}$.
* `not_isField_unitalSemidirect_localizationAway`,
  `unitalCompressedCommutingGraph_infiniteField`, `compressedCommutingGraph_infiniteField`:
  no unital semidirect product $\mathbb{Z}[1/m] \ltimes I$ is a field, and for every infinite field
  $F$, $\Lambda(F) \simeq \Lambda^1(F) \simeq K^\circ_{|F|}$.
* `exists_ring_compressedCommutingGraph_iso_completeLooped`,
  `exists_ring_unitalCompressedCommutingGraph_iso_completeLooped`:
  realization of $K^\circ_\alpha$ for every cardinal $\alpha \ge 1$.

## Source correspondence

* `part2_arXiv.tex`, Section 6 (`\label{sec:fields}`):
  `\label{th:field}`, `\label{thm:inf_field}`, and the final realization corollary.
-/

public section

namespace Papers.arxiv_2411_07358

universe u v

open scoped Cardinal

/-! ### Theorem `th:field`: Compressed Commuting Graphs of Finite Fields -/

section FiniteFields

private theorem finiteField_charP {F : Type u} [Field F] [Finite F]
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hcard : Nat.card F = p ^ n) :
    CharP F p := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨q, hchar_q, ⟨m, hq_prime, hcard_q⟩⟩ := FiniteField.card' F
  have hpow_eq : p ^ n = q ^ (m : ℕ) := by
    rw [← hcard, Nat.card_eq_fintype_card, hcard_q]
  have hp_eq_q : p = q := by
    have hdvd_pow : p ∣ q ^ (m : ℕ) := hpow_eq ▸ dvd_pow_self p (by omega)
    exact ((hq_prime.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hdvd_pow)).symm
  subst hp_eq_q
  exact hchar_q

private def subringEquivSubfield (F : Type u) [Field F] [Finite F] :
    Subring F ≃ Subfield F where
  toFun S :=
    S.toSubfield fun x hx ↦ by
      by_cases hx0 : x = 0
      · subst hx0
        simp
      · have : Finite S := Subtype.finite
        obtain ⟨i, j, hne, hij⟩ :=
          Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨x ^ (k + 1), pow_mem hx (k + 1)⟩ : S))
        wlog hlt : i < j generalizing i j
        · exact this j i hne.symm hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
        have hpow_eq : x ^ (i + 1) = x ^ (j + 1) := congrArg Subtype.val hij
        have hsplit : j + 1 = (i + 1) + (j - i) := by omega
        conv_rhs at hpow_eq => rw [hsplit, pow_add]
        have hunit : x ^ (j - i) = 1 :=
          mul_left_cancel₀ (pow_ne_zero (i + 1) hx0) (hpow_eq.symm.trans (mul_one _).symm)
        have hsub : (j - i - 1) + 1 = j - i := by omega
        have hmul : x * x ^ (j - i - 1) = 1 := by
          rw [← pow_succ', hsub, hunit]
        rw [inv_eq_of_mul_eq_one_right hmul]
        exact pow_mem hx (j - i - 1)
  invFun K := K.toSubring
  left_inv S := by
    ext x
    rfl
  right_inv K := by
    ext x
    rfl

private def subfieldEquivIntermediateField (F : Type u) [Field F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] :
    Subfield F ≃ IntermediateField (ZMod p) F where
  toFun K :=
    { carrier := (K : Set F)
      mul_mem' := fun hx hy ↦ mul_mem hx hy
      one_mem' := one_mem K
      add_mem' := fun hx hy ↦ add_mem hx hy
      zero_mem' := zero_mem K
      inv_mem' := fun _ hx ↦ inv_mem hx
      algebraMap_mem' := fun c ↦ by
        rw [← ZMod.natCast_zmod_val c, map_natCast]
        exact natCast_mem K c.val }
  invFun E := E.toSubfield
  left_inv K := by
    ext x
    rfl
  right_inv E := by
    ext x
    rfl

private theorem subring_eq_closure_singleton (F : Type u) [Field F] [Finite F] (S : Subring F) :
    ∃ a : F, Subring.closure ({a} : Set F) = S := by
  let K : Subfield F := subringEquivSubfield F S
  have : Finite K := Subtype.finite
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  refine ⟨((g : Kˣ) : K).1, le_antisymm ?_ ?_⟩
  · exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ((g : Kˣ) : K).2)
  · intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      exact zero_mem _
    · have hxK : (⟨x, hx⟩ : K) ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
      have hmem : Units.mk0 (⟨x, hx⟩ : K) hxK ∈ Submonoid.powers g := by
        rw [mem_powers_iff_mem_zpowers]
        exact hg _
      obtain ⟨k, hk⟩ := hmem
      have hkval : (((g : Kˣ) : K).1) ^ k = x := by
        have h1 := congrArg (fun u : Kˣ ↦ ((u : Kˣ) : K).1) hk
        simpa using h1
      rw [← hkval]
      exact pow_mem (Subring.subset_closure rfl) k

/-- Bijection between the vertices of $\Lambda^1(F)$ for a finite field $F$ of cardinality $p^n$
and the positive divisors of $n$. -/
noncomputable def unitalCompressedCommutingVertexEquivDivisors {F : Type u} [Field F] [Finite F]
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hcard : Nat.card F = p ^ n) :
    UnitalCompressedCommutingVertex F ≃ {d : ℕ // d ∈ n.divisors} := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := finiteField_charP hp hn hcard
  have : Algebra (ZMod p) F := ZMod.algebra F p
  have hfinrank : Module.finrank (ZMod p) F = n := by
    have hnatCard : Nat.card F = p ^ Module.finrank (ZMod p) F := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
    rw [hcard] at hnatCard
    exact (Nat.pow_right_injective hp.one_lt hnatCard).symm
  have hsurj : Function.Surjective (fun a : F ↦ Subring.closure ({a} : Set F)) :=
    subring_eq_closure_singleton F
  let eRange : Set.range (fun a : F ↦ Subring.closure ({a} : Set F)) ≃ Subring F :=
    Equiv.ofBijective Subtype.val ⟨Subtype.val_injective, fun S ↦ by
      obtain ⟨a, ha⟩ := hsurj S
      exact ⟨⟨S, ⟨a, ha⟩⟩, rfl⟩⟩
  let eDiv : {d : ℕ // d ∈ (Module.finrank (ZMod p) F).divisors} ≃
      {d : ℕ // d ∈ n.divisors} :=
    Equiv.subtypeEquivRight fun d ↦ by rw [hfinrank]
  exact ((unitalCompressedCommutingVertexEquivRange F).trans eRange).trans
    (((subringEquivSubfield F).trans (subfieldEquivIntermediateField F p)).trans
      ((IntermediateField.intermediateFieldEquivDivisors (ZMod p) F).trans eDiv))

/-- For a finite field $F$ of cardinality $p^n$ ($p$ prime, $n \ge 1$), the unital compressed
commuting graph $\Lambda^1(F)$ is isomorphic to the complete looped graph $K^\circ_{d(n)}$. -/
noncomputable def unitalCompressedCommutingGraph_finiteField {F : Type u} [Field F] [Finite F]
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hcard : Nat.card F = p ^ n) :
    unitalCompressedCommutingGraph F ≃ₗᵍ LoopGraph.completeLooped (Fin n.divisors.card) where
  toEquiv := (unitalCompressedCommutingVertexEquivDivisors hp hn hcard).trans
    (Fintype.equivFinOfCardEq (Fintype.card_coe n.divisors))
  map_rel_iff' {u v} := u.inductionOn fun _ ↦ v.inductionOn fun _ ↦ by
    simp [Commute.all]

/-- For a finite field $F$ with `Fintype.card F = p ^ n` ($p$ prime, $n \ge 1$),
$\Lambda^1(F) \simeq K^\circ_{d(n)}$. -/
noncomputable def unitalCompressedCommutingGraph_finiteField_fintype {F : Type u} [Field F]
    [Fintype F] {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hcard : Fintype.card F = p ^ n) :
    unitalCompressedCommutingGraph F ≃ₗᵍ LoopGraph.completeLooped (Fin n.divisors.card) :=
  unitalCompressedCommutingGraph_finiteField hp hn ((Nat.card_eq_fintype_card).trans hcard)

private theorem nonUnitalClosure_singleton_zero (R : Type u) [NonUnitalRing R] :
    NonUnitalSubring.closure ({(0 : R)} : Set R) = ⊥ := by
  apply le_antisymm
  · exact NonUnitalSubring.closure_le.mpr (Set.singleton_subset_iff.mpr (zero_mem _))
  · exact bot_le

private theorem one_mem_nonUnitalClosure_singleton_of_ne_zero {F : Type u} [Field F] [Finite F]
    {a : F} (ha : a ≠ 0) :
    (1 : F) ∈ NonUnitalSubring.closure ({a} : Set F) := by
  have : Fintype F := Fintype.ofFinite F
  have hpow : a ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one a ha
  have hcard2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card F - 1 ≠ 0)
  rw [← hpow, hk]
  clear hk hpow
  induction k with
  | zero =>
    simpa using NonUnitalSubring.subset_closure (rfl : a ∈ ({a} : Set F))
  | succ k ih =>
    rw [pow_succ]
    exact mul_mem ih (NonUnitalSubring.subset_closure rfl)

private theorem coe_nonUnitalClosure_singleton_eq_coe_subringClosure {F : Type u} [Field F]
    [Finite F] {a : F} (ha : a ≠ 0) :
    (NonUnitalSubring.closure ({a} : Set F) : Set F) = (Subring.closure ({a} : Set F) : Set F) := by
  apply Set.Subset.antisymm
  · let S : NonUnitalSubring F := (Subring.closure ({a} : Set F)).toNonUnitalSubring
    have ha_mem : a ∈ S := Subring.subset_closure rfl
    exact NonUnitalSubring.closure_le.mpr (Set.singleton_subset_iff.mpr ha_mem)
  · let S : Subring F :=
      { carrier := (NonUnitalSubring.closure ({a} : Set F) : Set F)
        mul_mem' := fun hx hy ↦ mul_mem hx hy
        one_mem' := one_mem_nonUnitalClosure_singleton_of_ne_zero ha
        add_mem' := fun hx hy ↦ add_mem hx hy
        zero_mem' := zero_mem _
        neg_mem' := fun hx ↦ neg_mem hx }
    have ha_mem : a ∈ S := NonUnitalSubring.subset_closure rfl
    exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ha_mem)

private theorem nonUnitalClosure_singleton_eq_iff_of_ne_zero {F : Type u} [Field F] [Finite F]
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    NonUnitalSubring.closure ({a} : Set F) = NonUnitalSubring.closure ({b} : Set F) ↔
      Subring.closure ({a} : Set F) = Subring.closure ({b} : Set F) := by
  simp only [SetLike.ext_iff, ← SetLike.mem_coe,
    coe_nonUnitalClosure_singleton_eq_coe_subringClosure ha,
    coe_nonUnitalClosure_singleton_eq_coe_subringClosure hb]

private noncomputable def nonzeroRep (F : Type u) [Field F] (a : F) : F := by
  classical
  exact if a = 0 then 1 else a

private theorem nonzeroRep_ne_zero (F : Type u) [Field F] (a : F) : nonzeroRep F a ≠ 0 := by
  classical
  change (if a = 0 then (1 : F) else a) ≠ 0
  split_ifs with ha
  · exact one_ne_zero
  · exact ha

private theorem subringClosure_nonzeroRep (F : Type u) [Field F] (a : F) :
    Subring.closure ({nonzeroRep F a} : Set F) = Subring.closure ({a} : Set F) := by
  classical
  change Subring.closure ({if a = 0 then (1 : F) else a} : Set F) = Subring.closure ({a} : Set F)
  split_ifs with ha
  · subst ha
    apply le_antisymm
    · exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (one_mem _))
    · exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (zero_mem _))
  · rfl

private noncomputable def unitalToNonUnitalVertex (F : Type u) [Field F] [Finite F] :
    UnitalCompressedCommutingVertex F → CompressedCommutingVertex F :=
  Quotient.lift (fun a : F ↦ CompressedCommutingVertex.mk (nonzeroRep F a))
    fun a b hab ↦ by
      rw [CompressedCommutingVertex.mk_eq_iff,
        nonUnitalClosure_singleton_eq_iff_of_ne_zero
          (nonzeroRep_ne_zero F a) (nonzeroRep_ne_zero F b),
        subringClosure_nonzeroRep F a, subringClosure_nonzeroRep F b]
      exact hab

private noncomputable def optionUnitalOfElement (F : Type u) [Field F] (a : F) :
    Option (UnitalCompressedCommutingVertex F) := by
  classical
  exact if a = 0 then none else some (UnitalCompressedCommutingVertex.mk a)

private theorem optionUnitalOfElement_zero (F : Type u) [Field F] :
    optionUnitalOfElement F 0 = none := by
  classical
  change (if (0 : F) = 0 then (none : Option (UnitalCompressedCommutingVertex F))
    else some (UnitalCompressedCommutingVertex.mk 0)) = none
  simp

private theorem optionUnitalOfElement_of_ne_zero {F : Type u} [Field F] {a : F} (ha : a ≠ 0) :
    optionUnitalOfElement F a = some (UnitalCompressedCommutingVertex.mk a) := by
  classical
  change (if a = 0 then (none : Option (UnitalCompressedCommutingVertex F))
    else some (UnitalCompressedCommutingVertex.mk a)) =
    some (UnitalCompressedCommutingVertex.mk a)
  split_ifs with h
  · exact absurd h ha
  · rfl

private noncomputable def nonUnitalToOptionUnitalVertex (F : Type u) [Field F] [Finite F] :
    CompressedCommutingVertex F → Option (UnitalCompressedCommutingVertex F) :=
  Quotient.lift (optionUnitalOfElement F) fun a b hab ↦ by
    change NonUnitalSubring.closure ({a} : Set F) = NonUnitalSubring.closure ({b} : Set F) at hab
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · rw [ha, hb]
      · exfalso
        have h1 : (1 : F) ∈ NonUnitalSubring.closure ({b} : Set F) :=
          one_mem_nonUnitalClosure_singleton_of_ne_zero hb
        rw [← hab, ha, nonUnitalClosure_singleton_zero, NonUnitalSubring.mem_bot] at h1
        exact one_ne_zero h1
    · by_cases hb : b = 0
      · exfalso
        have h1 : (1 : F) ∈ NonUnitalSubring.closure ({a} : Set F) :=
          one_mem_nonUnitalClosure_singleton_of_ne_zero ha
        rw [hab, hb, nonUnitalClosure_singleton_zero, NonUnitalSubring.mem_bot] at h1
        exact one_ne_zero h1
      · rw [optionUnitalOfElement_of_ne_zero ha, optionUnitalOfElement_of_ne_zero hb]
        congr 1
        rw [UnitalCompressedCommutingVertex.mk_eq_iff,
          ← nonUnitalClosure_singleton_eq_iff_of_ne_zero ha hb]
        exact hab

/-- Bijection between `Option (UnitalCompressedCommutingVertex F)` and `CompressedCommutingVertex F`
for a finite field `F`: `none` corresponds to `{0}` and `some v` corresponds to the nonzero
generator of the subfield `v`. -/
noncomputable def compressedCommutingVertexEquivOptionUnital (F : Type u) [Field F] [Finite F] :
    Option (UnitalCompressedCommutingVertex F) ≃ CompressedCommutingVertex F where
  toFun
    | none => CompressedCommutingVertex.mk 0
    | some v => unitalToNonUnitalVertex F v
  invFun := nonUnitalToOptionUnitalVertex F
  left_inv
    | none => optionUnitalOfElement_zero F
    | some v => v.inductionOn fun a ↦ by
      change optionUnitalOfElement F (nonzeroRep F a) =
        some (UnitalCompressedCommutingVertex.mk a)
      rw [optionUnitalOfElement_of_ne_zero (nonzeroRep_ne_zero F a)]
      congr 1
      rw [UnitalCompressedCommutingVertex.mk_eq_iff]
      exact subringClosure_nonzeroRep F a
  right_inv w := w.inductionOn fun a ↦ by
    by_cases ha : a = 0
    · subst ha
      have hval : nonUnitalToOptionUnitalVertex F (CompressedCommutingVertex.mk 0) = none :=
        optionUnitalOfElement_zero F
      change (match nonUnitalToOptionUnitalVertex F (CompressedCommutingVertex.mk 0) with
        | none => CompressedCommutingVertex.mk 0
        | some v => unitalToNonUnitalVertex F v) = CompressedCommutingVertex.mk 0
      rw [hval]
    · have hval : nonUnitalToOptionUnitalVertex F (CompressedCommutingVertex.mk a) =
          some (UnitalCompressedCommutingVertex.mk a) :=
        optionUnitalOfElement_of_ne_zero ha
      change (match nonUnitalToOptionUnitalVertex F (CompressedCommutingVertex.mk a) with
        | none => CompressedCommutingVertex.mk 0
        | some v => unitalToNonUnitalVertex F v) = CompressedCommutingVertex.mk a
      rw [hval]
      change CompressedCommutingVertex.mk (nonzeroRep F a) = CompressedCommutingVertex.mk a
      rw [CompressedCommutingVertex.mk_eq_iff,
        nonUnitalClosure_singleton_eq_iff_of_ne_zero (nonzeroRep_ne_zero F a) ha]
      exact subringClosure_nonzeroRep F a

/-- For a finite field $F$ of cardinality $p^n$ ($p$ prime, $n \ge 1$), the nonunital compressed
commuting graph $\Lambda(F)$ is isomorphic to the complete looped graph $K^\circ_{d(n)+1}$. -/
noncomputable def compressedCommutingGraph_finiteField {F : Type u} [Field F] [Finite F]
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hcard : Nat.card F = p ^ n) :
    compressedCommutingGraph F ≃ₗᵍ LoopGraph.completeLooped (Fin (n.divisors.card + 1)) where
  toEquiv := ((compressedCommutingVertexEquivOptionUnital F).symm.trans
    (Equiv.optionCongr (unitalCompressedCommutingVertexEquivDivisors hp hn hcard))).trans
      (Fintype.equivFinOfCardEq (by simp))
  map_rel_iff' {u v} := u.inductionOn fun _ ↦ v.inductionOn fun _ ↦ by
    simp [Commute.all]

/-- For a finite field $F$ with `Fintype.card F = p ^ n` ($p$ prime, $n \ge 1$),
$\Lambda(F) \simeq K^\circ_{d(n)+1}$. -/
noncomputable def compressedCommutingGraph_finiteField_fintype {F : Type u} [Field F] [Fintype F]
    {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) (hcard : Fintype.card F = p ^ n) :
    compressedCommutingGraph F ≃ₗᵍ LoopGraph.completeLooped (Fin (n.divisors.card + 1)) :=
  compressedCommutingGraph_finiteField hp hn ((Nat.card_eq_fintype_card).trans hcard)

end FiniteFields

/-! ### Theorem `thm:inf_field`: Compressed Commuting Graphs of Infinite Fields -/

section InfiniteFields

/-- No unital semidirect product $\mathbb{Z}[1/m] \ltimes I$ ($m \ge 1$) can be a field: $I$
embeds as a proper two-sided ideal, forcing $I = 0$, while $\mathbb{Z}[1/m]$ is not a field. -/
theorem not_isField_unitalSemidirect_localizationAway {m : ℕ} (hm : 1 ≤ m)
    {I : Type v} [NonUnitalRing I] [TwoSidedZRing (Localization.Away (m : ℤ)) I]
    {e : I} (he : IsUnitalSemidirect (Localization.Away (m : ℤ)) I e) :
    ¬ IsField (UnitalRingSemidirectProduct (Localization.Away (m : ℤ)) I e he) := by
  intro hf
  let Z := Localization.Away (m : ℤ)
  let R := UnitalRingSemidirectProduct Z I e he
  have hinjZ : Function.Injective (algebraMap ℤ Z) := intCast_localizationAway_injective hm
  have hI0 : ∀ x : I, x = 0 := by
    intro x
    by_cases hx : x = 0
    · exact hx
    · have ha_ne : (UnitalRingSemidirectProduct.mk (0 : Z) x : R) ≠ 0 := by
        intro h0
        exact hx (congrArg RingSemidirectProduct.snd h0)
      obtain ⟨b, hb⟩ := hf.mul_inv_cancel ha_ne
      have hfst : ((UnitalRingSemidirectProduct.mk (0 : Z) x : R) * b).fst = (1 : R).fst :=
        congrArg RingSemidirectProduct.fst hb
      change (0 : Z) * b.fst = (1 : Z) at hfst
      rw [zero_mul] at hfst
      have h01 : (0 : ℤ) = 1 := hinjZ (by simpa using hfst)
      exact False.elim (zero_ne_one h01)
  obtain ⟨p, hpm, hp⟩ := Nat.exists_infinite_primes (m + 1)
  let u : R := UnitalRingSemidirectProduct.mk (algebraMap ℤ Z (p : ℤ)) 0
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hfst : u.fst = (0 : R).fst := congrArg RingSemidirectProduct.fst hu0
    change algebraMap ℤ Z (p : ℤ) = 0 at hfst
    have hp0 : (p : ℤ) = 0 := hinjZ (by simpa using hfst)
    exact hp.ne_zero (Int.ofNat_eq_zero.mp hp0)
  obtain ⟨v, hv⟩ := hf.mul_inv_cancel hu_ne
  have hfst : (u * v).fst = (1 : R).fst := congrArg RingSemidirectProduct.fst hv
  change algebraMap ℤ Z (p : ℤ) * v.fst = 1 at hfst
  obtain ⟨k, n, hk⟩ := IsLocalization.Away.surj (S := Z) (m : ℤ) v.fst
  have hint_eq : algebraMap ℤ Z ((p : ℤ) * n) = algebraMap ℤ Z ((m : ℤ) ^ k) := by
    calc
      algebraMap ℤ Z ((p : ℤ) * n) = algebraMap ℤ Z (p : ℤ) * algebraMap ℤ Z n := map_mul _ _ _
      _ = algebraMap ℤ Z (p : ℤ) * (v.fst * algebraMap ℤ Z (m : ℤ) ^ k) := by rw [hk]
      _ = (algebraMap ℤ Z (p : ℤ) * v.fst) * algebraMap ℤ Z (m : ℤ) ^ k := by ring
      _ = (1 : Z) * algebraMap ℤ Z (m : ℤ) ^ k := by rw [hfst]
      _ = algebraMap ℤ Z ((m : ℤ) ^ k) := by rw [one_mul, map_pow]
  have hz_eq : (p : ℤ) * n = (m : ℤ) ^ k := hinjZ hint_eq
  have hp_dvd_mk : p ∣ m ^ k := Int.ofNat_dvd.mp ⟨n, hz_eq.symm⟩
  have hp_dvd_m : p ∣ m := hp.dvd_of_dvd_pow hp_dvd_mk
  have hp_le_m : p ≤ m := Nat.le_of_dvd hm hp_dvd_m
  omega

/-- For any infinite field $F$, the vertex set of $\Lambda^1(F)$ has cardinality $|F|$. -/
theorem mk_unitalCompressedCommutingVertex_infiniteField (F : Type u) [Field F] [Infinite F] :
    #(UnitalCompressedCommutingVertex F) = #F := by
  rcases mk_unitalCompressedCommutingVertex_eq_or_countable_charZero_linear F with
    heq | ⟨hF_aleph0, hchar0, _⟩
  · exact heq
  · have : CharP F 0 := ringChar.of_eq hchar0
    have : CharZero F := CharP.charP_to_charZero F
    let f : {p : ℕ // p.Prime} → UnitalCompressedCommutingVertex F :=
      fun p ↦ UnitalCompressedCommutingVertex.mk ((p.1 : F)⁻¹)
    have hf_inj : Function.Injective f := by
      rintro ⟨p, hp⟩ ⟨q, hq⟩ h
      simp only [f, UnitalCompressedCommutingVertex.mk_eq_iff] at h
      let S : Subring F :=
        { carrier := { y : F | ∃ (c : ℤ) (k : ℕ), ((q : F) ^ k) * y = (c : F) }
          mul_mem' := fun {a b} ⟨c₁, k₁, h₁⟩ ⟨c₂, k₂, h₂⟩ ↦ ⟨c₁ * c₂, k₁ + k₂, by
            calc ((q : F) ^ (k₁ + k₂)) * (a * b) =
                  (((q : F) ^ k₁) * a) * (((q : F) ^ k₂) * b) := by rw [pow_add]; ring
              _ = ((c₁ * c₂ : ℤ) : F) := by rw [h₁, h₂, Int.cast_mul]⟩
          one_mem' := ⟨1, 0, by simp⟩
          add_mem' := fun {a b} ⟨c₁, k₁, h₁⟩ ⟨c₂, k₂, h₂⟩ ↦
            ⟨((q : ℤ) ^ k₂) * c₁ + ((q : ℤ) ^ k₁) * c₂, k₁ + k₂, by
              calc ((q : F) ^ (k₁ + k₂)) * (a + b) =
                    ((q : F) ^ k₂) * (((q : F) ^ k₁) * a) +
                      ((q : F) ^ k₁) * (((q : F) ^ k₂) * b) := by rw [pow_add]; ring
                _ = ((((q : ℤ) ^ k₂) * c₁ + ((q : ℤ) ^ k₁) * c₂ : ℤ) : F) := by
                  rw [h₁, h₂, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_pow,
                    Int.cast_pow, Int.cast_natCast]⟩
          zero_mem' := ⟨0, 0, by simp⟩
          neg_mem' := fun ⟨c, k, h₁⟩ ↦ ⟨-c, k, by rw [mul_neg, h₁, Int.cast_neg]⟩ }
      have hq_ne : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      have hp_ne : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hq_inv_mem : (q : F)⁻¹ ∈ S := ⟨1, 1, by simp [mul_inv_cancel₀ hq_ne]⟩
      have hsub : Subring.closure ({(q : F)⁻¹} : Set F) ≤ S :=
        Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hq_inv_mem)
      have hp_mem : (p : F)⁻¹ ∈ Subring.closure ({(q : F)⁻¹} : Set F) :=
        h ▸ Subring.subset_closure rfl
      obtain ⟨c, k, hck⟩ := hsub hp_mem
      have hpow_eq : (((q ^ k : ℕ) : ℤ) : F) = ((c * (p : ℤ) : ℤ) : F) := by
        calc (((q ^ k : ℕ) : ℤ) : F) = (((q : F) ^ k) * (p : F)⁻¹) * (p : F) := by
              rw [Int.cast_natCast, Nat.cast_pow, mul_assoc, inv_mul_cancel₀ hp_ne, mul_one]
          _ = (c : F) * ((p : ℤ) : F) := by rw [hck, Int.cast_natCast]
          _ = ((c * (p : ℤ) : ℤ) : F) := (Int.cast_mul c (p : ℤ)).symm
      have hz_eq : ((q ^ k : ℕ) : ℤ) = c * (p : ℤ) := Int.cast_injective hpow_eq
      have hp_dvd_qk : p ∣ q ^ k := Int.ofNat_dvd.mp ⟨c, by simpa [mul_comm] using hz_eq⟩
      have hp_eq_q : p = q := ((hq.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hp_dvd_qk)).symm
      exact Subtype.ext hp_eq_q
    have : Infinite {p : ℕ // p.Prime} := Nat.infinite_setOfPred_prime.to_subtype
    have : Infinite (UnitalCompressedCommutingVertex F) := Infinite.of_injective f hf_inj
    exact le_antisymm Cardinal.mk_quotient_le (hF_aleph0 ▸ Cardinal.aleph0_le_mk _)

/-- For any infinite field $F$, $\Lambda^1(F) \simeq K^\circ_{|F|}$. -/
noncomputable def unitalCompressedCommutingGraph_infiniteField (F : Type u) [Field F] [Infinite F] :
    unitalCompressedCommutingGraph F ≃ₗᵍ LoopGraph.completeLooped F where
  toEquiv := Classical.choice (Cardinal.eq.mp (mk_unitalCompressedCommutingVertex_infiniteField F))
  map_rel_iff' {u v} := u.inductionOn fun _ ↦ v.inductionOn fun _ ↦ by
    simp [Commute.all]

/-- For any infinite field $F$, $\Lambda(F) \simeq K^\circ_{|F|}$. -/
noncomputable def compressedCommutingGraph_infiniteField (F : Type u) [Field F] [Infinite F] :
    compressedCommutingGraph F ≃ₗᵍ LoopGraph.completeLooped F where
  toEquiv := Classical.choice (Cardinal.eq.mp (mk_compressedCommutingVertex_eq F))
  map_rel_iff' {u v} := u.inductionOn fun _ ↦ v.inductionOn fun _ ↦ by
    simp [Commute.all]

end InfiniteFields

/-! ### Corollary: Realization of Every Complete Looped Graph -/

section RealizationCorollary

private theorem card_divisors_two_pow (k : ℕ) : (2 ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two k, Finset.card_map, Finset.card_range]

private theorem mk_fractionRing_mvPolynomial_ulift_zmod_two {X : Type u} [Infinite X] :
    #(FractionRing (MvPolynomial X (ULift.{u} (ZMod 2)))) = #X := by
  let R := MvPolynomial X (ULift.{u} (ZMod 2))
  let K := FractionRing R
  have hX_inf : ℵ₀ ≤ #X := Cardinal.aleph0_le_mk X
  have hR_le : #R ≤ #X := by
    have hfin1 : #(X →₀ ℕ) ≤ #X := by
      calc #(X →₀ ℕ) = max (Cardinal.lift.{0, u} #X) (Cardinal.lift.{u, 0} #ℕ) :=
            Cardinal.mk_finsupp_lift_of_infinite X ℕ
        _ = max #X ℵ₀ := by simp
        _ ≤ #X := le_of_eq (max_eq_left hX_inf)
    have : Infinite (X →₀ ℕ) :=
      Infinite.of_injective (fun x : X ↦ Finsupp.single x (1 : ℕ))
        (Finsupp.single_left_injective one_ne_zero)
    have hZ2_eq : #(ULift.{u} (ZMod 2)) = Cardinal.lift.{u} #(ZMod 2) :=
      (Cardinal.lift_id _).symm.trans (Cardinal.lift_mk_eq.mpr ⟨Equiv.ulift.{u, 0}⟩)
    have hZ2 : #(ULift.{u} (ZMod 2)) ≤ ℵ₀ := by
      rw [hZ2_eq, Cardinal.mk_fintype, ZMod.card]
      simp only [Nat.cast_ofNat, Cardinal.lift_ofNat]
      exact le_of_lt (Cardinal.natCast_lt_aleph0 (n := 2))
    calc #R ≤ #((X →₀ ℕ) →₀ ULift.{u} (ZMod 2)) :=
          Cardinal.mk_le_of_injective (f := fun p : R ↦ p.coeff)
            fun p q h ↦ MvPolynomial.ext p q fun m ↦ DFunLike.congr_fun h m
      _ = max (Cardinal.lift.{u, u} #(X →₀ ℕ)) (Cardinal.lift.{u, u} #(ULift.{u} (ZMod 2))) :=
          Cardinal.mk_finsupp_lift_of_infinite (X →₀ ℕ) (ULift.{u} (ZMod 2))
      _ = max #(X →₀ ℕ) #(ULift.{u} (ZMod 2)) := by simp
      _ ≤ max #X ℵ₀ := max_le_max hfin1 hZ2
      _ = #X := max_eq_left hX_inf
  have hK_le : #K ≤ #X := by
    let surjMap : R × R → K := fun p ↦ algebraMap R K p.1 * (algebraMap R K p.2)⁻¹
    have hsurj : Function.Surjective surjMap := by
      intro z
      obtain ⟨⟨a, s⟩, hzs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) z
      refine ⟨(a, s.1), ?_⟩
      dsimp only [surjMap]
      have hs_ne : algebraMap R K s.1 ≠ 0 := by
        intro hs0
        have hs1 : s.1 = 0 := IsFractionRing.injective R K (hs0.trans (map_zero _).symm)
        exact nonZeroDivisors.ne_zero s.2 hs1
      have hspec : z * algebraMap R K s.1 = algebraMap R K a := by
        rw [← hzs, mul_comm]
        exact IsLocalization.mk'_spec' K a s
      exact ((eq_mul_inv_iff_mul_eq₀ hs_ne).mpr hspec).symm
    calc #K ≤ #(R × R) := Cardinal.mk_le_of_surjective hsurj
      _ = #R * #R := by simp [Cardinal.mk_prod]
      _ ≤ #X * #X := mul_le_mul' hR_le hR_le
      _ = #X := Cardinal.mul_eq_self hX_inf
  have hX_le : #X ≤ #K := by
    refine Cardinal.mk_le_of_injective
      (f := fun x : X ↦ algebraMap R K (MvPolynomial.X x)) fun x y hxy ↦ ?_
    exact MvPolynomial.X_injective (IsFractionRing.injective R K hxy)
  exact le_antisymm hK_le hX_le

private def compressedCommutingGraph_punit :
    compressedCommutingGraph PUnit.{u + 1} ≃ₗᵍ LoopGraph.completeLooped PUnit.{u + 1} where
  toEquiv :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ CompressedCommutingVertex.mk PUnit.unit
      left_inv := fun v ↦ v.inductionOn fun x ↦ by
        cases x
        rfl
      right_inv := fun x ↦ by
        cases x
        rfl }
  map_rel_iff' {u v} := u.inductionOn fun _ ↦ v.inductionOn fun _ ↦ by
    simp

private def unitalCompressedCommutingGraph_punit :
    unitalCompressedCommutingGraph PUnit.{u + 1} ≃ₗᵍ LoopGraph.completeLooped PUnit.{u + 1} where
  toEquiv :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ UnitalCompressedCommutingVertex.mk PUnit.unit
      left_inv := fun v ↦ v.inductionOn fun x ↦ by
        cases x
        rfl
      right_inv := fun x ↦ by
        cases x
        rfl }
  map_rel_iff' {u v} := u.inductionOn fun _ ↦ v.inductionOn fun _ ↦ by
    simp

/-- For every cardinal $\alpha \ge 1$, there exists a ring $R$ whose nonunital compressed commuting
graph $\Lambda(R)$ is isomorphic to $K^\circ_\alpha$. -/
theorem exists_ring_compressedCommutingGraph_iso_completeLooped
    {α : Cardinal.{u}} (hα : 1 ≤ α) :
    ∃ (R : Type u) (_ : NonUnitalRing R),
      Nonempty (compressedCommutingGraph R ≃ₗᵍ LoopGraph.completeLooped α.out) := by
  by_cases hα1 : α = 1
  · subst hα1
    have hpunit : #PUnit.{u + 1} = 1 := Cardinal.mk_punit
    have h1 : #(1 : Cardinal.{u}).out = 1 := Cardinal.mk_out 1
    obtain ⟨e⟩ := Cardinal.eq.mp (hpunit.trans h1.symm)
    exact ⟨PUnit.{u + 1}, inferInstance,
      ⟨compressedCommutingGraph_punit.trans (LoopGraphIso.ofCompleteLooped e)⟩⟩
  · by_cases hfin : α < ℵ₀
    · let k : ℕ := α.toNat
      have hα_cast : (k : Cardinal.{u}) = α := Cardinal.cast_toNat_of_lt_aleph0 hfin
      have hk_ge2 : 2 ≤ k := by
        have hk_ne0 : k ≠ 0 := by
          intro hk0
          rw [← hα_cast, hk0, Nat.cast_zero] at hα
          exact not_lt_of_ge hα zero_lt_one
        have hk_ne1 : k ≠ 1 := by
          intro hk1
          apply hα1
          rw [← hα_cast, hk1, Nat.cast_one]
        omega
      let n : ℕ := 2 ^ (k - 2)
      have hn_pos : 1 ≤ n := Nat.one_le_two_pow
      let R := ULift.{u} (GaloisField 2 n)
      have hcard : Nat.card R = 2 ^ n := by
        rw [Nat.card_ulift, GaloisField.card 2 n (Nat.ne_of_gt hn_pos)]
      have hdiv_card : n.divisors.card + 1 = k := by
        dsimp only [n]
        rw [card_divisors_two_pow (k - 2)]
        omega
      have heq_card : #(ULift.{u} (Fin (n.divisors.card + 1))) = #α.out := by
        simp [hdiv_card, hα_cast, Cardinal.mk_out]
      obtain ⟨e⟩ := Cardinal.eq.mp heq_card
      exact ⟨R, inferInstance,
        ⟨(compressedCommutingGraph_finiteField Nat.prime_two hn_pos hcard).trans
          (LoopGraphIso.ofCompleteLooped (Equiv.ulift.symm.trans e))⟩⟩
    · have hinf_α : ℵ₀ ≤ α := not_lt.mp hfin
      have : Infinite α.out := Cardinal.infinite_iff.mpr (by rwa [Cardinal.mk_out])
      have : Infinite (FractionRing (MvPolynomial α.out (ULift.{u} (ZMod 2)))) :=
        Infinite.of_injective
          (fun x : α.out ↦
            algebraMap (MvPolynomial α.out (ULift.{u} (ZMod 2)))
              (FractionRing (MvPolynomial α.out (ULift.{u} (ZMod 2)))) (MvPolynomial.X x))
          fun x y hxy ↦
            MvPolynomial.X_injective
              (IsFractionRing.injective (MvPolynomial α.out (ULift.{u} (ZMod 2))) _ hxy)
      have heq_card : #(FractionRing (MvPolynomial α.out (ULift.{u} (ZMod 2)))) = #α.out := by
        rw [mk_fractionRing_mvPolynomial_ulift_zmod_two, Cardinal.mk_out]
      obtain ⟨e⟩ := Cardinal.eq.mp heq_card
      exact ⟨FractionRing (MvPolynomial α.out (ULift.{u} (ZMod 2))),
        inferInstance,
        ⟨(compressedCommutingGraph_infiniteField
            (FractionRing (MvPolynomial α.out (ULift.{u} (ZMod 2))))).trans
          (LoopGraphIso.ofCompleteLooped e)⟩⟩

/-- For every cardinal $\alpha \ge 1$, there exists a unital ring $R$ whose unital compressed
commuting graph $\Lambda^1(R)$ is isomorphic to $K^\circ_\alpha$. -/
theorem exists_ring_unitalCompressedCommutingGraph_iso_completeLooped
    {α : Cardinal.{u}} (hα : 1 ≤ α) :
    ∃ (R : Type u) (_ : Ring R),
      Nonempty (unitalCompressedCommutingGraph R ≃ₗᵍ LoopGraph.completeLooped α.out) := by
  by_cases hα1 : α = 1
  · subst hα1
    have hpunit : #PUnit.{u + 1} = 1 := Cardinal.mk_punit
    have h1 : #(1 : Cardinal.{u}).out = 1 := Cardinal.mk_out 1
    obtain ⟨e⟩ := Cardinal.eq.mp (hpunit.trans h1.symm)
    exact ⟨PUnit.{u + 1}, inferInstance,
      ⟨unitalCompressedCommutingGraph_punit.trans (LoopGraphIso.ofCompleteLooped e)⟩⟩
  · by_cases hfin : α < ℵ₀
    · let k : ℕ := α.toNat
      have hα_cast : (k : Cardinal.{u}) = α := Cardinal.cast_toNat_of_lt_aleph0 hfin
      have hk_ge2 : 2 ≤ k := by
        have hk_ne0 : k ≠ 0 := by
          intro hk0
          rw [← hα_cast, hk0, Nat.cast_zero] at hα
          exact not_lt_of_ge hα zero_lt_one
        have hk_ne1 : k ≠ 1 := by
          intro hk1
          apply hα1
          rw [← hα_cast, hk1, Nat.cast_one]
        omega
      let n : ℕ := 2 ^ (k - 1)
      have hn_pos : 1 ≤ n := Nat.one_le_two_pow
      let R := ULift.{u} (GaloisField 2 n)
      have hcard : Nat.card R = 2 ^ n := by
        rw [Nat.card_ulift, GaloisField.card 2 n (Nat.ne_of_gt hn_pos)]
      have hdiv_card : n.divisors.card = k := by
        dsimp only [n]
        rw [card_divisors_two_pow (k - 1)]
        omega
      have heq_card : #(ULift.{u} (Fin n.divisors.card)) = #α.out := by
        simp [hdiv_card, hα_cast, Cardinal.mk_out]
      obtain ⟨e⟩ := Cardinal.eq.mp heq_card
      exact ⟨R, inferInstance,
        ⟨(unitalCompressedCommutingGraph_finiteField Nat.prime_two hn_pos hcard).trans
          (LoopGraphIso.ofCompleteLooped (Equiv.ulift.symm.trans e))⟩⟩
    · have hinf_α : ℵ₀ ≤ α := not_lt.mp hfin
      have : Infinite α.out := Cardinal.infinite_iff.mpr (by rwa [Cardinal.mk_out])
      have : Infinite (FractionRing (MvPolynomial α.out (ULift.{u} (ZMod 2)))) :=
        Infinite.of_injective
          (fun x : α.out ↦
            algebraMap (MvPolynomial α.out (ULift.{u} (ZMod 2)))
              (FractionRing (MvPolynomial α.out (ULift.{u} (ZMod 2)))) (MvPolynomial.X x))
          fun x y hxy ↦
            MvPolynomial.X_injective
              (IsFractionRing.injective (MvPolynomial α.out (ULift.{u} (ZMod 2))) _ hxy)
      have heq_card : #(FractionRing (MvPolynomial α.out (ULift.{u} (ZMod 2)))) = #α.out := by
        rw [mk_fractionRing_mvPolynomial_ulift_zmod_two, Cardinal.mk_out]
      obtain ⟨e⟩ := Cardinal.eq.mp heq_card
      exact ⟨FractionRing (MvPolynomial α.out (ULift.{u} (ZMod 2))),
        inferInstance,
        ⟨(unitalCompressedCommutingGraph_infiniteField
            (FractionRing (MvPolynomial α.out (ULift.{u} (ZMod 2))))).trans
          (LoopGraphIso.ofCompleteLooped e)⟩⟩

end RealizationCorollary

end Papers.arxiv_2411_07358
