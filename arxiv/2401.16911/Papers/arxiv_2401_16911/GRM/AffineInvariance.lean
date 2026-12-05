module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.GRM.AffineCode
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Kasami–Lin–Peterson Characterization and Affine-Invariance Counterexample

Formalization of the affine-invariance defining-set characterization at the end of Definition 12
(`main.tex` lines 289–290) of José Joaquín Bernal, *"Generalized Reed-Muller codes: A new
construction of information sets"* (`arXiv:2401.16911v1`):

* Sharp Kasami–Lin–Peterson criterion `isAffineInvariantCode_extendedCodeOfDefiningSet_iff`:
  for a $q$-cyclotomic-coset-closed $D \subseteq \mathbb{Z}_n$,
  `extendedCodeOfDefiningSet F α D` is affine-invariant iff $0 \in D$ and $D$ is closed under
  nonzero binomial shadows modulo $\mathrm{char}(F)$.
* Concrete compiling counterexample `counterexample_affine_converse` (with non-vacuity witness
  `exists_counterexample_affine_converse` over $\mathbb{F}_2$ and $\mathrm{GaloisField}\ 2\ 3$)
  refuting the unamended converse claim at `main.tex` lines 289–290.

## Main declarations

* `Papers.«arxiv-2401.16911».evalExtendedWord_eq_sum_fieldExpEnum`,
  `Papers.«arxiv-2401.16911».isAffineInvariantCode_extendedCodeOfDefiningSet_iff`,
  `Papers.«arxiv-2401.16911».counterexample_affine_converse`,
  `Papers.«arxiv-2401.16911».exists_isPrimitiveRoot_galoisField_two_three`,
  `Papers.«arxiv-2401.16911».exists_counterexample_affine_converse`.

## Source correspondence

* `main.tex`: Section IV (`\label{GRMcodes}`, lines 289–290).

## Formalization Notes

* At `main.tex` lines 289–290, the converse assertion that every $q$-cyclotomic-coset-closed
  subset containing $0$ defines an affine-invariant code is false in general: such a subset defines
  an extended cyclic code, and affine invariance additionally requires binomial shadow closure
  (`isAffineInvariantCode_extendedCodeOfDefiningSet_iff`). Over $\mathbb{F}_2$ and
  $\mathrm{GaloisField}\ 2\ 3$ ($n = 7$), $D = \{0, 3, 5, 6\}$ gives a $4$-dimensional extended
  cyclic code that is not affine-invariant (`counterexample_affine_converse`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_16911

open Finset Polynomial

/-! ### 1. Kasami–Lin–Peterson characterization and counterexample -/

section AffineInvarianceCriteria

variable {F E : Type*} {n : ℕ}

/-- For every $s \in \mathbb{N}$ (including $s = 0$), `evalExtendedWord α s c` equals the sum
$\sum_{j} c_j \cdot \mathrm{enumG}(j)^s$ under `enumG = fieldExpEnum n hα hn`. -/
theorem evalExtendedWord_eq_sum_fieldExpEnum [Field F] [Field E] [Fintype E] [Algebra F E]
    [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (hn : Fintype.card E = n + 1)
    (s : ℕ) (c : Option (ZMod n) → F) :
    evalExtendedWord α s c =
      ∑ j : Option (ZMod n), algebraMap F E (c j) * (fieldExpEnum n hα hn j) ^ s := by
  rw [Fintype.sum_option, fieldExpEnum_none, evalExtendedWord_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fieldExpEnum_some, ← pow_mul, mul_comm s i.val, pow_mul]

private lemma evalExtendedWord_affineCoordPerm_symm [Field F] [Field E] [Fintype E]
    [Algebra F E] [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    (hn : Fintype.card E = n + 1) (a : Eˣ) (b : E) (s : ℕ) (c : Option (ZMod n) → F) :
    evalExtendedWord α s
        (LinearEquiv.funCongrLeft F F (affineCoordPerm (fieldExpEnum n hα hn) a b).symm c) =
      ∑ t ∈ Finset.range (s + 1),
        (algebraMap F E (s.choose t : F) * (a : E) ^ t * evalExtendedWord α t c) * b ^ (s - t) := by
  let enumG := fieldExpEnum n hα hn
  let σ := affineCoordPerm enumG a b
  rw [evalExtendedWord_eq_sum_fieldExpEnum hα hn]
  have hreindex :
      (∑ j : Option (ZMod n),
          algebraMap F E (LinearEquiv.funCongrLeft F F σ.symm c j) * (enumG j) ^ s) =
        ∑ j : Option (ZMod n), algebraMap F E (c j) * ((a : E) * enumG j + b) ^ s := by
    refine (Fintype.sum_equiv σ _ _ fun j ↦ ?_).symm
    change algebraMap F E (c j) * ((a : E) * enumG j + b) ^ s =
      algebraMap F E (c (σ.symm (σ j))) * (enumG (σ j)) ^ s
    rw [σ.symm_apply_apply, affineCoordPerm_apply]
    simp [enumG]
  rw [hreindex]
  have hexpand : ∀ j : Option (ZMod n),
      algebraMap F E (c j) * ((a : E) * enumG j + b) ^ s =
        ∑ t ∈ Finset.range (s + 1),
          (algebraMap F E (s.choose t : F) * (a : E) ^ t *
            (algebraMap F E (c j) * (enumG j) ^ t)) * b ^ (s - t) := fun j ↦ by
    rw [add_pow ((a : E) * enumG j) b s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_pow, ← map_natCast (algebraMap F E) (s.choose t)]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hfactor : ∀ j : Option (ZMod n),
      (algebraMap F E (s.choose t : F) * (a : E) ^ t *
          (algebraMap F E (c j) * (enumG j) ^ t)) * b ^ (s - t) =
        (algebraMap F E (s.choose t : F) * (a : E) ^ t * b ^ (s - t)) *
          (algebraMap F E (c j) * (enumG j) ^ t) := fun j ↦ by ring
  simp_rw [hfactor, ← Finset.mul_sum]
  dsimp only [enumG]
  rw [← evalExtendedWord_eq_sum_fieldExpEnum hα hn t c]
  ring

/-- Kasami–Lin–Peterson characterization of affine-invariant codes: over a finite field $F$ and
extension $E$ of cardinality $n + 1$ with primitive $n$-th root $\alpha \in E$, for any
$q$-cyclotomic-coset-closed $D \subseteq \mathbb{Z}_n$, `extendedCodeOfDefiningSet F α D` is
affine-invariant if and only if $0 \in D$ and $D$ is closed under nonzero binomial shadows
($s \in D,\, t \le s,\, \binom{s}{t} \neq 0 \text{ in } F \implies t \bmod n \in D$). -/
theorem isAffineInvariantCode_extendedCodeOfDefiningSet_iff [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    (hn : Fintype.card E = n + 1) {D : Finset (ZMod n)}
    (hD : IsCyclotomicCosetClosed (Fintype.card F) n D) :
    IsAffineInvariantCode (fieldExpEnum n hα hn) (extendedCodeOfDefiningSet F α D) ↔
      (0 : ZMod n) ∈ D ∧
        ∀ s ∈ D, ∀ t ≤ s.val, (Nat.choose s.val t : F) ≠ 0 → (t : ZMod n) ∈ D := by
  let enumG := fieldExpEnum n hα hn
  let C := extendedCodeOfDefiningSet F α D
  constructor
  · intro haff
    have h0 : (0 : ZMod n) ∈ D := by
      by_contra h0_not
      let c₀ : Option (ZMod n) → F := Pi.single (none : Option (ZMod n)) (1 : F)
      have hc₀ : c₀ ∈ C := by
        rw [mem_extendedCodeOfDefiningSet_iff]
        intro s hs
        have hs0 : s ≠ 0 := ne_of_mem_of_not_mem hs h0_not
        rw [evalExtendedWord_of_pos α (ZMod.val_pos.mpr hs0), evalCyclicWord_def]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hci : c₀ (some i) = 0 := Pi.single_eq_of_ne (by simp) _
        change algebraMap F E (c₀ (some i)) * _ = 0
        rw [hci, map_zero, zero_mul]
      have hsum := (isExtendedCyclicCode_iff.mp haff.isExtendedCyclicCode).2 c₀ hc₀
      have hsum1 : ∑ j : Option (ZMod n), c₀ j = 1 := by
        rw [Fintype.sum_option]
        have hnone : c₀ none = 1 := Pi.single_eq_same _ _
        have hsome : (∑ i : ZMod n, c₀ (some i)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Pi.single_eq_of_ne (by simp) _
        rw [hnone, hsome, add_zero]
      exact one_ne_zero (hsum1.symm.trans hsum)
    have hqn : Nat.Coprime (Fintype.card F) n := by
      let d := Module.finrank F E
      have hcardE : Fintype.card E = Fintype.card F ^ d := Module.card_eq_pow_finrank
      have hd_pos : 0 < d := by
        by_contra hd0
        have hd_eq : d = 0 := by omega
        rw [hd_eq, pow_zero] at hcardE
        have hn_pos := NeZero.pos n
        omega
      have hn_add : n + 1 = Fintype.card F ^ d := by omega
      refine Nat.coprime_of_dvd fun p hp hpf hpn ↦ ?_
      have hpq : p ∣ n + 1 := hn_add ▸ dvd_pow hpf hd_pos.ne'
      exact hp.not_dvd_one ((Nat.dvd_add_right hpn).mp hpq)
    have hExtDef : extendedDefiningSet α C = (D : Set (ZMod n)) :=
      extendedDefiningSet_extendedCodeOfDefiningSet hqn hα h0 hD
    refine ⟨h0, fun s hs t ht hchoose ↦ ?_⟩
    have ht_lt : t < n := lt_of_le_of_lt ht s.val_lt
    have ht_val : (t : ZMod n).val = t := ZMod.val_natCast_of_lt ht_lt
    rw [← Finset.mem_coe, ← hExtDef, mem_extendedDefiningSet_iff]
    intro c hc
    rw [ht_val]
    let P : E[X] := ∑ k ∈ Finset.range (s.val + 1),
      Polynomial.monomial (s.val - k)
        (algebraMap F E (s.val.choose k : F) * evalExtendedWord α k c)
    have hP_eval : ∀ b : E, P.eval b = 0 := fun b ↦ by
      rw [Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_monomial]
      have hpow : ∀ k ∈ Finset.range (s.val + 1),
          (algebraMap F E (s.val.choose k : F) * evalExtendedWord α k c) * b ^ (s.val - k) =
            (algebraMap F E (s.val.choose k : F) * ((1 : Eˣ) : E) ^ k *
              evalExtendedWord α k c) * b ^ (s.val - k) := fun k _ ↦ by
        simp
      rw [Finset.sum_congr rfl hpow, ← evalExtendedWord_affineCoordPerm_symm hα hn (1 : Eˣ) b]
      have hperm := (isAffineInvariantCode_iff.mp haff).2 (1 : Eˣ) b
      rw [TauCeti.mem_permutationAut] at hperm
      have hmem :
          LinearEquiv.funCongrLeft F F (affineCoordPerm enumG (1 : Eˣ) b).symm c ∈ C := by
        dsimp only [C]
        rw [← hperm.2]
        exact Submodule.mem_map_of_mem hc
      exact (mem_extendedCodeOfDefiningSet_iff.mp hmem) s hs
    have hP_deg : P.degree < (Fintype.card E : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro k _
      refine lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) ?_
      have hs_lt := s.val_lt
      exact_mod_cast (show s.val - k < Fintype.card E by omega)
    have hP0 : P = 0 := by
      classical
      by_contra hne
      have hsub : (Finset.univ : Finset E) ⊆ P.roots.toFinset := fun b _ ↦
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hP_eval b))
      have hcard_le : Fintype.card E ≤ P.natDegree :=
        (Finset.card_le_card hsub).trans
          ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
      have hdeg_lt : P.natDegree < Fintype.card E :=
        (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hP_deg
      omega
    have hcoeff : P.coeff (s.val - t) = 0 := by rw [hP0, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hcoeff
    have hcoeff_single :
        (∑ k ∈ Finset.range (s.val + 1),
            (Polynomial.monomial (s.val - k)
              (algebraMap F E (s.val.choose k : F) * evalExtendedWord α k c)).coeff
              (s.val - t)) =
          algebraMap F E (s.val.choose t : F) * evalExtendedWord α t c := by
      rw [Finset.sum_eq_single t]
      · simp
      · intro k hk hkt
        have hk_le : k ≤ s.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Polynomial.coeff_monomial, Finsupp.single_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)) hnot
    rw [hcoeff_single, mul_eq_zero] at hcoeff
    rcases hcoeff with hc0 | he0
    · exact absurd ((algebraMap F E).injective (hc0.trans (map_zero _).symm)) hchoose
    · exact he0
  · rintro ⟨h0, hshadow⟩
    rw [isAffineInvariantCode_iff]
    refine ⟨isExtendedCyclicCode_extendedCodeOfDefiningSet hα.pow_eq_one h0, fun a b ↦ ?_⟩
    rw [TauCeti.mem_permutationAut]
    refine ⟨TauCeti.funCongrLeft_mem_permutationGroup _, ?_⟩
    have hmap_le : ∀ (u : Eˣ) (v : E),
        C.map (LinearEquiv.funCongrLeft F F (affineCoordPerm enumG u v).symm).toLinearMap ≤
          C := by
      intro u v y hy
      obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hy
      dsimp only [C]
      rw [mem_extendedCodeOfDefiningSet_iff]
      intro s hs
      dsimp only [LinearEquiv.coe_toLinearMap]
      rw [evalExtendedWord_affineCoordPerm_symm hα hn u v s.val c]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have ht_le : t ≤ s.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      by_cases hch : (Nat.choose s.val t : F) = 0
      · simp [hch]
      · have htD : (t : ZMod n) ∈ D := hshadow s hs t ht_le hch
        have ht_val : (t : ZMod n).val = t :=
          ZMod.val_natCast_of_lt (lt_of_le_of_lt ht_le s.val_lt)
        have heval : evalExtendedWord α t c = 0 := by
          rw [← ht_val]
          exact mem_extendedCodeOfDefiningSet_iff.mp hc (t : ZMod n) htD
        simp [heval]
    refine le_antisymm (hmap_le a b) ?_
    intro y hy
    refine ⟨(LinearEquiv.funCongrLeft F F (affineCoordPerm enumG a b).symm).symm y,
      ?_, LinearEquiv.apply_symm_apply _ y⟩
    have hsymm :
        ((LinearEquiv.funCongrLeft F F (affineCoordPerm enumG a b).symm).symm y :
          Option (ZMod n) → F) =
          LinearEquiv.funCongrLeft F F
            (affineCoordPerm enumG a⁻¹ (-(↑a⁻¹ : E) * b)).symm y := by
      ext j
      change y (affineCoordPerm enumG a b j) =
        y ((affineCoordPerm enumG a⁻¹ (-(↑a⁻¹ : E) * b)).symm j)
      congr 1
      apply enumG.injective
      rw [affineCoordPerm_apply, affineCoordPerm_def]
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
        affineEquivRing_symm_apply, inv_inv]
      rw [neg_mul, sub_neg_eq_add, mul_add, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, one_mul]
    simp only [SetLike.mem_coe]
    rw [hsymm]
    exact hmap_le a⁻¹ (-(↑a⁻¹ : E) * b) ⟨y, hy, rfl⟩

private lemma cyclotomicCoset_seven_two_three :
    ZMod.cyclotomicCoset 7 2 3 = ({3, 5, 6} : Finset (ZMod 7)) := by
  ext x
  rw [ZMod.mem_cyclotomicCoset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    have hpow3 : ((2 : ℕ) : ZMod 7) ^ 3 = 1 := by decide
    have hpowk : ((2 : ℕ) : ZMod 7) ^ k = ((2 : ℕ) : ZMod 7) ^ (k % 3) := by
      conv_lhs => rw [← Nat.div_add_mod k 3]
      rw [pow_add, pow_mul, hpow3, one_pow, one_mul]
    rw [hpowk]
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h | h | h <;> rw [h] <;> decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩

/-- Over $F = \mathbb{F}_2$ and any extension field $E$ of cardinality $8$ with primitive $7$-th
root of unity $\alpha \in E$, the subset $D = \{0\} \cup C_7(3) = \{0, 3, 5, 6\} \subseteq
\mathbb{Z}_7$ contains $0$ and is $2$-cyclotomic-coset closed, and
`C = extendedCodeOfDefiningSet (ZMod 2) α D` is a $4$-dimensional extended cyclic code whose full
defining set on `Fin 8` equals $\{0, 3, 5, 6\}$, yet `C` is not affine-invariant. -/
theorem counterexample_affine_converse
    {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (hcard : Fintype.card E = 7 + 1) {α : E} (hα : IsPrimitiveRoot α 7) :
    let D : Finset (ZMod 7) := insert 0 (ZMod.cyclotomicCoset 7 2 3)
    let C : TauCeti.LinearCode (ZMod 2) (Option (ZMod 7)) :=
      extendedCodeOfDefiningSet (ZMod 2) α D
    (0 : ZMod 7) ∈ D ∧
      IsCyclotomicCosetClosed (Fintype.card (ZMod 2)) 7 D ∧
      IsExtendedCyclicCode C ∧
      Module.finrank (ZMod 2) C = 4 ∧
      Fin.last 7 ∉ extendedFullDefiningSet α C ∧
      ¬ IsAffineInvariantCode (fieldExpEnum 7 hα hcard) C := by
  let D : Finset (ZMod 7) := insert 0 (ZMod.cyclotomicCoset 7 2 3)
  let C : TauCeti.LinearCode (ZMod 2) (Option (ZMod 7)) :=
    extendedCodeOfDefiningSet (ZMod 2) α D
  have hD_eq : D = ({0, 3, 5, 6} : Finset (ZMod 7)) := by
    simp only [D, cyclotomicCoset_seven_two_three]
  have hD_erase_eq : D.erase 0 = ({3, 5, 6} : Finset (ZMod 7)) := by
    rw [hD_eq]; decide
  have h0 : (0 : ZMod 7) ∈ D := Finset.mem_insert_self _ _
  have hD : IsCyclotomicCosetClosed (Fintype.card (ZMod 2)) 7 D := by
    rw [isCyclotomicCosetClosed_iff, ZMod.card, hD_eq]
    decide
  have hExt : IsExtendedCyclicCode C :=
    isExtendedCyclicCode_extendedCodeOfDefiningSet hα.pow_eq_one h0
  have hD_erase : IsCyclotomicCosetClosed (Fintype.card (ZMod 2)) 7 (D.erase 0) := by
    rw [isCyclotomicCosetClosed_iff, ZMod.card, hD_erase_eq]
    decide
  have hdim : Module.finrank (ZMod 2) C = 4 := by
    rw [show C = extendedCodeOfDefiningSet (ZMod 2) α D from rfl,
      extendedCodeOfDefiningSet_eq_parityExtension α h0, TauCeti.finrank_parityExtension,
      finrank_cyclicCodeOfDefiningSet (by decide) hα (D.erase 0) hD_erase, hD_erase_eq]
    decide
  have hlast : Fin.last 7 ∉ extendedFullDefiningSet α C := by
    intro hmem
    let c1 : Option (ZMod 7) → ZMod 2 := fun _ ↦ 1
    have hc1 : c1 ∈ C := by
      rw [mem_extendedCodeOfDefiningSet_iff]
      intro s hs
      have heval_sum : evalExtendedWord α s.val c1 =
          ∑ j : Option (ZMod 7), (fieldExpEnum 7 hα hcard j) ^ s.val := by
        rw [evalExtendedWord_eq_sum_fieldExpEnum hα hcard]
        simp [c1]
      rw [heval_sum, Fintype.sum_option, fieldExpEnum_none]
      simp only [fieldExpEnum_some]
      by_cases hs0 : s = 0
      · subst hs0
        simp only [ZMod.val_zero, pow_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one]
        have hchar : (8 : E) = 0 := by
          have h2 : ((8 : ℕ) : ZMod 2) = 0 := by decide
          calc (8 : E) = algebraMap (ZMod 2) E ((8 : ℕ) : ZMod 2) := (map_natCast _ 8).symm
            _ = 0 := by rw [h2, map_zero]
        simpa [show (1 : E) + 7 = 8 by norm_num] using hchar
      · have hs_pos : 0 < s.val := ZMod.val_pos.mpr hs0
        rw [zero_pow hs_pos.ne', zero_add]
        have hζ1 : α ^ s.val ≠ 1 := fun heq ↦
          hs0 (ZMod.val_injective 7 (by
            have hdvd := hα.dvd_of_pow_eq_one s.val heq
            have hlt := s.val_lt
            exact Nat.eq_zero_of_dvd_of_lt hdvd hlt))
        have hζ7 : (α ^ s.val) ^ 7 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
        have hgeom : (α ^ s.val - 1) * ∑ i : ZMod 7, (α ^ s.val) ^ i.val = 0 := by
          have hfin :
              (∑ i : ZMod 7, (α ^ s.val) ^ i.val) =
                ∑ k ∈ Finset.range 7, (α ^ s.val) ^ k := by
            rw [← Fin.sum_univ_eq_sum_range]
            exact (Fintype.sum_equiv (ZMod.finEquiv 7).toEquiv _ _ fun k ↦ by
              change (α ^ s.val) ^ (k : ℕ) = (α ^ s.val) ^ (ZMod.finEquiv 7 k).val
              rfl).symm
          rw [hfin]
          have hmg := mul_geom_sum (α ^ s.val) 7
          rw [hζ7, sub_self] at hmg
          exact hmg
        have hpow_comm : ∀ i : ZMod 7, (α ^ i.val) ^ s.val = (α ^ s.val) ^ i.val :=
          fun i ↦ by rw [← pow_mul, mul_comm, pow_mul]
        simp_rw [hpow_comm]
        exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ1)
    have h7 := mem_extendedFullDefiningSet_iff.mp hmem c1 hc1
    rw [Fin.val_last, evalExtendedWord_of_pos α (by decide : 0 < 7), evalCyclicWord_def] at h7
    have hsum7 :
        (∑ i : ZMod 7, algebraMap (ZMod 2) E ((c1 ∘ some) i) * (α ^ 7) ^ i.val) =
          ((7 : ℕ) : E) := by
      simp only [c1, Function.comp_apply, map_one, hα.pow_eq_one, one_pow,
        Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [hsum7] at h7
    have h7_eq1 : ((7 : ℕ) : E) = 1 := by
      have hmod : ((7 : ℕ) : ZMod 2) = 1 := by decide
      calc ((7 : ℕ) : E) = algebraMap (ZMod 2) E ((7 : ℕ) : ZMod 2) := (map_natCast _ 7).symm
        _ = 1 := by rw [hmod, map_one]
    exact one_ne_zero (h7_eq1.symm.trans h7)
  refine ⟨h0, hD, hExt, hdim, hlast, fun haff ↦ ?_⟩
  have h1 := ((isAffineInvariantCode_extendedCodeOfDefiningSet_iff hα hcard hD).mp haff).2
    3 (by rw [hD_eq]; decide) 1 (by decide) (by decide)
  rw [hD_eq] at h1
  revert h1
  decide

/-- Existence of a primitive $7$-th root of unity in `GaloisField 2 3`. -/
theorem exists_isPrimitiveRoot_galoisField_two_three :
    ∃ α : GaloisField 2 3, IsPrimitiveRoot α 7 := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 3)ˣ)
  have hcardE : Nat.card (GaloisField 2 3) = 8 := by
    rw [GaloisField.card 2 3 (by decide)]
    norm_num
  have hcardU : Nat.card (GaloisField 2 3)ˣ = 7 := by
    rw [Nat.card_units, hcardE]
  have hord : orderOf u = 7 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, hcardU]
  refine ⟨(u : GaloisField 2 3), (IsPrimitiveRoot.iff_def _ _).mpr ⟨?_, fun k hk ↦ ?_⟩⟩
  · have hu7 : u ^ 7 = 1 := by rw [← hord, pow_orderOf_eq_one]
    simp only [← Units.val_pow_eq_pow_val, hu7, Units.val_one]
  · have hku : u ^ k = 1 := Units.val_injective (by simpa only [Units.val_pow_eq_pow_val])
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hku

/-- Non-vacuity witness for `counterexample_affine_converse` in `GaloisField 2 3`. -/
theorem exists_counterexample_affine_converse :
    ∃ (inst : Fintype (GaloisField 2 3)) (α : GaloisField 2 3)
      (hα : IsPrimitiveRoot α 7) (hcard : @Fintype.card (GaloisField 2 3) inst = 7 + 1),
      let D : Finset (ZMod 7) := insert 0 (ZMod.cyclotomicCoset 7 2 3)
      let C : TauCeti.LinearCode (ZMod 2) (Option (ZMod 7)) :=
        extendedCodeOfDefiningSet (ZMod 2) α D
      (0 : ZMod 7) ∈ D ∧
        IsCyclotomicCosetClosed (Fintype.card (ZMod 2)) 7 D ∧
        IsExtendedCyclicCode C ∧
        Module.finrank (ZMod 2) C = 4 ∧
        Fin.last 7 ∉ extendedFullDefiningSet α C ∧
        ¬ IsAffineInvariantCode
          (@fieldExpEnum (GaloisField 2 3) 7 _ _ inst α hα hcard) C := by
  let inst : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  let _ : Fintype (GaloisField 2 3) := inst
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_galoisField_two_three
  have hcard : @Fintype.card (GaloisField 2 3) inst = 7 + 1 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    norm_num
  exact ⟨inst, α, hα, hcard, counterexample_affine_converse hcard hα⟩

end AffineInvarianceCriteria

end Papers.arxiv_2401_16911
