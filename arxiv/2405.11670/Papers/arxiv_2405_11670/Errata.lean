module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Themba Dube, Amartya Goswami, "On z-elements of multiplicative lattices", arXiv:2405.11670,
https://arxiv.org/abs/2405.11670. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.MultiplicativeLattice.Noether
public import Mathlib.Data.Fintype.Order
public import Papers.arxiv_2405_11670.ZStarElements

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Rat.Floor
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith

/-!
# Intended-Domain Witnesses and Statement-Discrepancy Counterexamples

This module establishes:

1. **Intended-domain joint non-vacuity witnesses**: verifies that the standing hypotheses
   (`MultiplicativeLattice.IsIntegral`, `IsCompactlyGeneratedMul`) and distinguished classes
   (`IsSemisimple`, `IsSZI`, `IsPZ`, `IsRegular`, `IsQuasiLocal`, `IsZNoetherian`, totally ordered
   `ZElements`) are jointly inhabited on genuine non-degenerate multiplicative lattices:
   `Ideal ℤ`, `OfFrame (Fin 3)`, and `OfFrame (Bool × Bool)`.
2. **Compiling counterexamples for the four compiled-source discrepancies documented in
   `README.md#formalization-notes`**:
   - **Erratum 1 (Lemma 3.2(6))**: in `Ideal ConvRatSeq` of the commutative ring
     `ConvRatSeq` of convergent rational sequences, $\bot$ is a $z$-element, yet there exists a
     minimal prime ideal $P$ over $\bot$ with
     $P \notin \mathcal{Z}(\mathrm{Ideal}\,\mathrm{ConvRatSeq})$, and
     $\{x \in \mathcal{Z}(\mathrm{Ideal}\,\mathrm{ConvRatSeq}) \mid x \le P\}$ has no maximal
     element.
   - **Erratum 2 (Propositions 3.11 and 3.12)**: on `OfFrame (Fin 3)` and `OfFrame (Bool × Bool)`,
     the complete quantale/lattice homomorphism `collapseHom` has empty set-theoretic preimages
     $\phi^{-1}(m) = \emptyset \subseteq \mathcal{Z}(\mathrm{OfFrame}(\mathrm{Fin}\,3))$ for every
     maximal element $m$, yet $0 \in \phi^{-1}(\bot)$ is not a $z$-element of `OfFrame (Fin 3)`.
   - **Erratum 3 (Proposition 4.6, (1) ⇒ (3))**: in `Ideal ConvRatSeq`, binary
     joins of $z$-elements are $z$-elements, yet the countable nonempty ascending join
     $\bigvee_{k \in \mathbb{N}} a_k$ of $z$-elements is not a $z$-element.
   - **Erratum 4 (Theorem 4.9, literal $\mathrm{c}\ell$-only reading)**: the identity map on
     `OfFrame (Fin 3)` is a surjective multiplicative lattice homomorphism, while
     `ZElements (OfFrame (Fin 3))` has cardinality $2 \neq 3$.

## Main declarations

- `Papers.arxiv_2405_11670.finThree_witness`, `Papers.arxiv_2405_11670.boolProd_witness`,
  `Papers.arxiv_2405_11670.idealInt_witness`: joint intended-domain witnesses.
- `Papers.arxiv_2405_11670.erratum_prop3_11_and_3_12_counterexample`,
  `Papers.arxiv_2405_11670.erratum_thm4_5_literal_counterexample`,
  `Papers.arxiv_2405_11670.ConvRatSeq`,
  `Papers.arxiv_2405_11670.ConvRatSeq.erratum_lemma3_2_6_counterexample`,
  `Papers.arxiv_2405_11670.ConvRatSeq.erratum_prop4_2_counterexample`.

## Source correspondence

Counterexamples and witnesses for `main.tex` (`arXiv:2405.11670`):
- Lemma 3.2(6): `ConvRatSeq.erratum_lemma3_2_6_counterexample`.
- Propositions 3.11 & 3.12: `erratum_prop3_11_and_3_12_counterexample`.
- Proposition 4.6: `ConvRatSeq.erratum_prop4_2_counterexample`.
- Theorem 4.9: `erratum_thm4_5_literal_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2405_11670

open MultiplicativeLattice

/-! ### 1. Finite Frame Witnesses (`OfFrame (Fin 3)` and `OfFrame (Bool × Bool)`) -/

section FiniteFrameWitnesses

/-- In `OfFrame (Fin 3)`, the unique maximal element is `OfFrame.equiv.symm 1`. -/
theorem isMaximal_ofFrame_finThree_iff {m : OfFrame (Fin 3)} :
    IsMaximal m ↔ m = OfFrame.equiv.symm (1 : Fin 3) := by
  rw [isMaximal_iff_isCoatom, ← OfFrame.orderIso.isCoatom_iff]
  obtain ⟨m⟩ := m
  change (m ≠ (2 : Fin 3) ∧ ∀ x : Fin 3, m < x → x = (2 : Fin 3)) ↔
    (⟨m⟩ : OfFrame (Fin 3)) = ⟨1⟩
  simp only [OfFrame.ext_iff]
  fin_cases m <;> decide

/-- In `OfFrame (Fin 3)`, an element is a $z$-element iff it is `1` or `2`. -/
theorem isZElement_ofFrame_finThree_iff {x : OfFrame (Fin 3)} :
    IsZElement x ↔ x = OfFrame.equiv.symm (1 : Fin 3) ∨ x = OfFrame.equiv.symm (2 : Fin 3) := by
  obtain ⟨x, rfl⟩ := OfFrame.equiv.symm.surjective x
  constructor
  · intro hx
    fin_cases x
    · exfalso
      exact not_isZElement_of_lt_unique_isMaximal
        (m := OfFrame.equiv.symm (1 : Fin 3)) (isMaximal_ofFrame_finThree_iff.mpr rfl)
        (fun _ hm ↦ isMaximal_ofFrame_finThree_iff.mp hm)
        (show (0 : Fin 3) < (1 : Fin 3) by decide) hx
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · rw [h]
      exact isZElement_of_isMaximal (isMaximal_ofFrame_finThree_iff.mpr rfl)
    · rw [h]
      exact isZElement_top

/-- Joint witness on `OfFrame (Fin 3)`: nontrivial, compact-product generated, $szi$, quasi-local,
$z$-Noetherian, non-semisimple, with every $z$-element $z$-strongly irreducible (inhabiting
Proposition 5.4 non-vacuously). -/
theorem finThree_witness :
    Nontrivial (OfFrame (Fin 3)) ∧
    IsCompactlyGeneratedMul (OfFrame (Fin 3)) ∧
    IsSZI (OfFrame (Fin 3)) ∧
    Papers.arxiv_2405_11670.IsQuasiLocal (OfFrame (Fin 3)) ∧
    IsZNoetherian (OfFrame (Fin 3)) ∧
    ¬ IsSemisimple (OfFrame (Fin 3)) ∧
    (∀ x : OfFrame (Fin 3), IsZElement x → IsZStronglyIrreducible x) := by
  have : Finite (OfFrame (Fin 3)) := Finite.of_equiv (Fin 3) OfFrame.equiv.symm
  have : Nontrivial (OfFrame (Fin 3)) := OfFrame.equiv.nontrivial
  refine ⟨inferInstance, inferInstance, isSZI_ofFrame (Fin 3), Set.toFinite _,
    isZNoetherian_iff_wellFoundedGT.mpr inferInstance, ?_, ?_⟩
  · intro hss
    have h0 : IsZElement (OfFrame.equiv.symm (0 : Fin 3)) := isZElement_bot_of_isSemisimple hss
    rcases isZElement_ofFrame_finThree_iff.mp h0 with h | h
    · exact absurd (OfFrame.equiv.symm.injective h) (by decide)
    · exact absurd (OfFrame.equiv.symm.injective h) (by decide)
  · intro x hx
    refine ⟨hx, fun a b _ _ hab ↦ ?_⟩
    obtain ⟨a, rfl⟩ := OfFrame.equiv.symm.surjective a
    obtain ⟨b, rfl⟩ := OfFrame.equiv.symm.surjective b
    rcases le_total (α := Fin 3) a b with h | h
    · exact Or.inl ((inf_eq_left.mpr h) ▸ hab)
    · exact Or.inr ((inf_eq_right.mpr h) ▸ hab)

/-- In `OfFrame (Bool × Bool)`, the maximal elements are `(true, false)` and `(false, true)`. -/
theorem isMaximal_ofFrame_boolProd_iff {m : OfFrame (Bool × Bool)} :
    IsMaximal m ↔ m = OfFrame.equiv.symm (true, false) ∨ m = OfFrame.equiv.symm (false, true) := by
  rw [isMaximal_iff_isCoatom, ← OfFrame.orderIso.isCoatom_iff]
  obtain ⟨⟨a, b⟩⟩ := m
  change ((a, b) ≠ (true, true) ∧ ∀ x : Bool × Bool, (a, b) < x → x = (true, true)) ↔
    (⟨(a, b)⟩ : OfFrame (Bool × Bool)) = ⟨(true, false)⟩ ∨
      (⟨(a, b)⟩ : OfFrame (Bool × Bool)) = ⟨(false, true)⟩
  simp only [OfFrame.ext_iff, Prod.forall, lt_iff_le_and_ne]
  cases a <;> cases b <;> decide

/-- Joint witness on `OfFrame (Bool × Bool)`: nontrivial, compact-product generated, regular,
semisimple, $szi$, $pz$, quasi-local, and $z$-Noetherian. -/
theorem boolProd_witness :
    Nontrivial (OfFrame (Bool × Bool)) ∧
    IsCompactlyGeneratedMul (OfFrame (Bool × Bool)) ∧
    IsRegular (OfFrame (Bool × Bool)) ∧
    IsSemisimple (OfFrame (Bool × Bool)) ∧
    IsSZI (OfFrame (Bool × Bool)) ∧
    IsPZ (OfFrame (Bool × Bool)) ∧
    Papers.arxiv_2405_11670.IsQuasiLocal (OfFrame (Bool × Bool)) ∧
    IsZNoetherian (OfFrame (Bool × Bool)) := by
  have : Finite (OfFrame (Bool × Bool)) := Finite.of_equiv (Bool × Bool) OfFrame.equiv.symm
  have : Nontrivial (OfFrame (Bool × Bool)) := OfFrame.equiv.nontrivial
  have hreg : IsRegular (OfFrame (Bool × Bool)) := fun c _ ↦ by
    obtain ⟨⟨a, b⟩⟩ := c
    refine ⟨⟨(!a, !b)⟩, ?_⟩
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨OfFrame.ext ?_, OfFrame.ext ?_⟩ <;> cases a <;> cases b <;> decide
  have hall_z : ∀ x : OfFrame (Bool × Bool), IsZElement x := fun x ↦
    isStrongZElement_iff_isZElement.mp (isStrongZElement_of_isRegular hreg x)
  have hss : IsSemisimple (OfFrame (Bool × Bool)) := by
    rw [isSemisimple_iff, ← basicZ_bot]
    exact isZElement_iff_basicZ_eq.mp (hall_z ⊥)
  exact ⟨inferInstance, inferInstance, hreg, hss, isSZI_ofFrame (Bool × Bool),
    fun p _ ↦ hall_z p, Set.toFinite _, isZNoetherian_iff_wellFoundedGT.mpr inferInstance⟩

/-! ### 2. Commutative Ring Ideal Witness (`Ideal ℤ`) -/

/-- Joint intended-domain witness on `Ideal ℤ`: nontrivial, compact-product generated, semisimple,
$z$-Noetherian, and NOT $szi$ (witnessing strictness of the $szi$ hypothesis in Theorem 3.9 and
Proposition 4.4(9)), with concrete prime/maximal $z$-element `(2)` and non-$z$-element `(4)`. -/
theorem idealInt_witness :
    Nontrivial (Ideal ℤ) ∧
    IsCompactlyGeneratedMul (Ideal ℤ) ∧
    IsSemisimple (Ideal ℤ) ∧
    IsZNoetherian (Ideal ℤ) ∧
    ¬ IsSZI (Ideal ℤ) ∧
    IsZElement (Ideal.span ({(2 : ℤ)} : Set ℤ)) ∧
    ¬ IsZElement (Ideal.span ({(4 : ℤ)} : Set ℤ)) := by
  have hmax2 : IsMaximal (Ideal.span ({(2 : ℤ)} : Set ℤ)) :=
    isMaximal_iff_isCoatom.mpr
      (PrincipalIdealRing.isMaximal_of_irreducible
        (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible).out
  have hz2 : IsZElement (Ideal.span ({(2 : ℤ)} : Set ℤ)) := isZElement_of_isMaximal hmax2
  have hnot_szi : ¬ IsSZI (Ideal ℤ) := by
    intro hszi
    have h2 : basicZ (Ideal.span ({(2 : ℤ)} : Set ℤ)) = Ideal.span ({(2 : ℤ)} : Set ℤ) :=
      basicZ_of_isMaximal hmax2
    have hsq := hszi (Ideal.span ({(2 : ℤ)} : Set ℤ))
    rw [h2, Ideal.span_singleton_mul_span_singleton] at hsq
    have hmem : (2 : ℤ) ∈ Ideal.span ({(2 : ℤ) * 2} : Set ℤ) :=
      hsq ▸ Ideal.subset_span rfl
    rw [Ideal.mem_span_singleton] at hmem
    omega
  have hnot_z4 : ¬ IsZElement (Ideal.span ({(4 : ℤ)} : Set ℤ)) := by
    intro hz4
    have hpow : Ideal.span ({(4 : ℤ)} : Set ℤ) = Ideal.span ({(2 : ℤ)} : Set ℤ) ^ 2 := by
      rw [sq, Ideal.span_singleton_mul_span_singleton]
      norm_num
    have h2le : Ideal.span ({(2 : ℤ)} : Set ℤ) ≤ Ideal.span ({(4 : ℤ)} : Set ℤ) := by
      calc
        Ideal.span ({(2 : ℤ)} : Set ℤ) ≤ basicZ (Ideal.span ({(2 : ℤ)} : Set ℤ)) := le_basicZ _
        _ = basicZ (Ideal.span ({(2 : ℤ)} : Set ℤ) ^ 2) := (basicZ_pow _ (by decide)).symm
        _ = basicZ (Ideal.span ({(4 : ℤ)} : Set ℤ)) := by rw [← hpow]
        _ = Ideal.span ({(4 : ℤ)} : Set ℤ) := isZElement_iff_basicZ_eq.mp hz4
    have hmem : (2 : ℤ) ∈ Ideal.span ({(4 : ℤ)} : Set ℤ) := h2le (Ideal.subset_span rfl)
    rw [Ideal.mem_span_singleton] at hmem
    omega
  have hss : IsSemisimple (Ideal ℤ) := by
    rw [isSemisimple_iff, eq_bot_iff]
    intro n hn
    by_contra hne
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    have hmaxp : IsMaximal (Ideal.span ({(p : ℤ)} : Set ℤ)) :=
      isMaximal_iff_isCoatom.mpr
        (PrincipalIdealRing.isMaximal_of_irreducible
          (Nat.prime_iff_prime_int.mp hp_prime).irreducible).out
    have hle : jacobsonRadical (Ideal ℤ) ≤ Ideal.span ({(p : ℤ)} : Set ℤ) := sInf_le hmaxp
    have hmem : n ∈ Ideal.span ({(p : ℤ)} : Set ℤ) := hle hn
    rw [Ideal.mem_span_singleton] at hmem
    have hdvd : p ∣ n.natAbs := Int.ofNat_dvd_left.mp hmem
    have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hne
    have hle_abs : p ≤ n.natAbs := Nat.le_of_dvd hpos hdvd
    omega
  refine ⟨inferInstance, inferInstance, hss, ?_, hnot_szi, hz2, hnot_z4⟩
  rw [isZNoetherian_iff_wellFoundedGT]
  exact inferInstance

/-! ### 3. Counterexample to Propositions 3.11 and 3.12 (Erratum 2) -/

/-- The collapsing homomorphism $\phi : \mathrm{OfFrame}(\mathrm{Fin}\,3) \to
\mathrm{OfFrame}(\mathrm{Bool} \times \mathrm{Bool})$ sending $0 \mapsto (\bot,\bot)$ and
$1, 2 \mapsto (\top,\top)$, preserving arbitrary joins, binary meets, multiplication, and
$\top$. -/
def collapseHom : QuantaleHom (OfFrame (Fin 3)) (OfFrame (Bool × Bool)) where
  toFun x :=
    OfFrame.equiv.symm (if x.of = (0 : Fin 3) then (false, false) else (true, true))
  map_sSup' S := by
    by_cases h0 : (sSup S).of = (0 : Fin 3)
    · have hlhs : OfFrame.equiv.symm (if (sSup S).of = (0 : Fin 3)
          then (false, false) else (true, true)) = (⊥ : OfFrame (Bool × Bool)) := by
        simp only [h0, ↓reduceIte]; rfl
      rw [hlhs]
      symm
      rw [eq_bot_iff]
      refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx_le : x.of ≤ (0 : Fin 3) := (OfFrame.of_le_of.mpr (le_sSup hx)).trans_eq h0
      have hx0 : x.of = (0 : Fin 3) := le_antisymm hx_le bot_le
      simp only [hx0, ↓reduceIte]
      exact le_rfl
    · have hlhs : OfFrame.equiv.symm (if (sSup S).of = (0 : Fin 3)
          then (false, false) else (true, true)) = (⊤ : OfFrame (Bool × Bool)) := by
        simp only [h0, ↓reduceIte]; rfl
      rw [hlhs]
      symm
      apply top_unique
      have hex : ∃ x ∈ S, x.of ≠ (0 : Fin 3) := by
        by_contra hall
        push Not at hall
        apply h0
        have hsup_le : sSup S ≤ (⊥ : OfFrame (Fin 3)) :=
          sSup_le fun x hx ↦ OfFrame.ext (hall x hx) |>.le
        exact congrArg OfFrame.of (le_antisymm hsup_le bot_le)
      obtain ⟨x, hxS, hx0⟩ := hex
      have hxval : OfFrame.equiv.symm (if x.of = (0 : Fin 3)
          then (false, false) else (true, true)) = (⊤ : OfFrame (Bool × Bool)) := by
        simp only [hx0, ↓reduceIte]; rfl
      exact hxval ▸ le_sSup (Set.mem_image_of_mem _ hxS)
  map_mul' a b := by
    obtain ⟨a'⟩ := a
    obtain ⟨b'⟩ := b
    apply OfFrame.ext
    fin_cases a' <;> fin_cases b' <;> decide
  map_top' := rfl

/-- `collapseHom` also preserves binary meets (so it is a homomorphism under both the paper's
Section 3 definition and the full quantale-homomorphism definition). -/
theorem collapseHom_map_inf (a b : OfFrame (Fin 3)) :
    collapseHom (a ⊓ b) = collapseHom a ⊓ collapseHom b :=
  collapseHom.map_mul a b

/-- **Erratum 2 (Propositions 3.11 and 3.12 counterexample)**: for the complete multiplicative
lattice homomorphism `collapseHom : OfFrame (Fin 3) → OfFrame (Bool × Bool)`, every maximal
element $m \in \mathcal{M}(\mathrm{OfFrame}(\mathrm{Bool} \times \mathrm{Bool}))$ has
$\phi^{-1}(m) = \emptyset \subseteq \mathcal{Z}(\mathrm{OfFrame}(\mathrm{Fin}\,3))$, and
$a_1 = (\top,\bot), a_2 = (\bot,\top)$ satisfy $a_1 \wedge a_2 = \bot$ with
$\phi^{-1}(a_i) \subseteq \mathcal{Z}(\mathrm{OfFrame}(\mathrm{Fin}\,3))$, yet
$0 \in \phi^{-1}(\bot)$ is not a $z$-element of `OfFrame (Fin 3)`. -/
theorem erratum_prop3_11_and_3_12_counterexample :
    (∀ m : OfFrame (Bool × Bool), IsMaximal m →
      ∀ x : OfFrame (Fin 3), collapseHom x = m → IsZElement x) ∧
    (∃ a₁ a₂ : OfFrame (Bool × Bool), a₁ ⊓ a₂ = ⊥ ∧
      (∀ x, collapseHom x = a₁ → IsZElement x) ∧
      (∀ x, collapseHom x = a₂ → IsZElement x)) ∧
    (∃ j : OfFrame (Bool × Bool), IsZElement j ∧
      ∃ x : OfFrame (Fin 3), collapseHom x = j ∧ ¬ IsZElement x) ∧
    (∃ x : OfFrame (Fin 3), collapseHom x = ⊥ ∧ ¬ IsZElement x) := by
  have hmax_empty : ∀ m : OfFrame (Bool × Bool), IsMaximal m →
      ∀ x : OfFrame (Fin 3), collapseHom x = m → IsZElement x := by
    intro m hm x hxm
    have hval : collapseHom x = OfFrame.equiv.symm (false, false) ∨
        collapseHom x = OfFrame.equiv.symm (true, true) := by
      by_cases h0 : x.of = (0 : Fin 3)
      · left; exact congrArg OfFrame.equiv.symm (by simp [h0])
      · right; exact congrArg OfFrame.equiv.symm (by simp [h0])
    rcases isMaximal_ofFrame_boolProd_iff.mp hm with rfl | rfl <;>
    · rcases hval with h | h
      · exact absurd (OfFrame.equiv.symm.injective (h.symm.trans hxm)) (by decide)
      · exact absurd (OfFrame.equiv.symm.injective (h.symm.trans hxm)) (by decide)
  have h0_notz : ¬ IsZElement (OfFrame.equiv.symm (0 : Fin 3)) := by
    intro h0
    rcases isZElement_ofFrame_finThree_iff.mp h0 with h | h
    · exact absurd (OfFrame.equiv.symm.injective h) (by decide)
    · exact absurd (OfFrame.equiv.symm.injective h) (by decide)
  have h0_bot : collapseHom (OfFrame.equiv.symm (0 : Fin 3)) = ⊥ := rfl
  refine ⟨hmax_empty, ⟨OfFrame.equiv.symm (true, false), OfFrame.equiv.symm (false, true), rfl,
      hmax_empty _ (isMaximal_ofFrame_boolProd_iff.mpr (Or.inl rfl)),
      hmax_empty _ (isMaximal_ofFrame_boolProd_iff.mpr (Or.inr rfl))⟩,
    ⟨⊥, isZElement_bot_of_isSemisimple boolProd_witness.2.2.2.1,
      OfFrame.equiv.symm (0 : Fin 3), h0_bot, h0_notz⟩,
    ⟨OfFrame.equiv.symm (0 : Fin 3), h0_bot, h0_notz⟩⟩

/-! ### 4. Counterexample to Literal $\mathrm{c}\ell$-Only Reading of Theorem 4.9 (Erratum 4) -/

/-- **Erratum 4 (Theorem 4.9 literal reading counterexample)**: the identity map on
`OfFrame (Fin 3)` is a surjective multiplicative lattice homomorphism, yet
`ZElements (OfFrame (Fin 3))` is not isomorphic (or even bijective) to `OfFrame (Fin 3)`. -/
theorem erratum_thm4_5_literal_counterexample :
    ∃ (φ : QuantaleHom (OfFrame (Fin 3)) (OfFrame (Fin 3))),
      Function.Surjective φ ∧
      IsEmpty (QuantaleIso (ZElements (OfFrame (Fin 3))) (OfFrame (Fin 3))) := by
  let idHom : QuantaleHom (OfFrame (Fin 3)) (OfFrame (Fin 3)) :=
    { toFun := id
      map_sSup' := fun s ↦ by simp
      map_mul' := fun _ _ ↦ rfl
      map_top' := rfl }
  refine ⟨idHom, Function.surjective_id, ⟨fun e ↦ ?_⟩⟩
  have hsub : ∀ x : ZElements (OfFrame (Fin 3)),
      x.val = OfFrame.equiv.symm (1 : Fin 3) ∨ x.val = OfFrame.equiv.symm (2 : Fin 3) := fun x ↦
    isZElement_ofFrame_finThree_iff.mp x.isZElement_val
  let f : ZElements (OfFrame (Fin 3)) → Bool :=
    fun x ↦ OfFrame.equiv x.val == (1 : Fin 3)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    ext
    rcases hsub x with hx | hx <;> rcases hsub y with hy | hy
    · rw [hx, hy]
    · exfalso
      simp only [f, hx, hy, Equiv.apply_symm_apply] at hxy
      exact absurd hxy (by decide)
    · exfalso
      simp only [f, hx, hy, Equiv.apply_symm_apply] at hxy
      exact absurd hxy (by decide)
    · rw [hx, hy]
  have hcomp : Function.Injective (f ∘ e.toOrderIso.symm ∘ OfFrame.equiv.symm) :=
    hf_inj.comp (e.toOrderIso.symm.injective.comp OfFrame.equiv.symm.injective)
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card Bool :=
    Fintype.card_le_of_injective _ hcomp
  have h3 : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have h2 : Fintype.card Bool = 2 := Fintype.card_bool
  omega

end FiniteFrameWitnesses

/-! ### 5. Convergent Rational Sequences `ConvRatSeq` (Counterexamples to Errata 1 & 3) -/

section ConvergentRatSeq

/-- A rational sequence $f : \mathbb{N} \to \mathbb{Q}$ converges to $L \in \mathbb{Q}$. -/
def RatSeqTendsTo (f : ℕ → ℚ) (L : ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |f n - L| < ε

/-- The limit of a convergent rational sequence is unique. -/
theorem ratSeqTendsTo_unique {f : ℕ → ℚ} {L₁ L₂ : ℚ}
    (h₁ : RatSeqTendsTo f L₁) (h₂ : RatSeqTendsTo f L₂) : L₁ = L₂ := by
  by_contra hne
  have hpos : 0 < |L₁ - L₂| / 2 := by positivity [abs_pos.mpr (sub_ne_zero.mpr hne)]
  obtain ⟨N₁, hN₁⟩ := h₁ _ hpos
  obtain ⟨N₂, hN₂⟩ := h₂ _ hpos
  let N := max N₁ N₂
  have h1 := hN₁ N (le_max_left _ _)
  have h2 := hN₂ N (le_max_right _ _)
  have htri : |L₁ - L₂| ≤ |f N - L₁| + |f N - L₂| := by
    have heq : L₁ - L₂ = -(f N - L₁) + (f N - L₂) := by ring
    rw [heq]
    calc
      |-(f N - L₁) + (f N - L₂)| ≤ |-(f N - L₁)| + |f N - L₂| := abs_add_le _ _
      _ = |f N - L₁| + |f N - L₂| := by rw [abs_neg]
  linarith

/-- Constant sequences converge to their constant value. -/
theorem ratSeqTendsTo_const (c : ℚ) : RatSeqTendsTo (fun _ ↦ c) c :=
  fun _ hε ↦ ⟨0, fun _ _ ↦ by simpa using hε⟩

/-- Termwise sum of convergent rational sequences converges to the sum of their limits. -/
theorem ratSeqTendsTo_add {f g : ℕ → ℚ} {L₁ L₂ : ℚ}
    (hf : RatSeqTendsTo f L₁) (hg : RatSeqTendsTo g L₂) :
    RatSeqTendsTo (fun n ↦ f n + g n) (L₁ + L₂) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn)
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  have heq : f n + g n - (L₁ + L₂) = (f n - L₁) + (g n - L₂) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Termwise negation of a convergent rational sequence converges to the negated limit. -/
theorem ratSeqTendsTo_neg {f : ℕ → ℚ} {L : ℚ} (hf : RatSeqTendsTo f L) :
    RatSeqTendsTo (fun n ↦ -f n) (-L) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have heq : -f n - -L = -(f n - L) := by ring
  rw [heq, abs_neg]
  exact hN n hn

/-- Termwise product of convergent rational sequences converges to the product of their limits. -/
theorem ratSeqTendsTo_mul {f g : ℕ → ℚ} {L₁ L₂ : ℚ}
    (hf : RatSeqTendsTo f L₁) (hg : RatSeqTendsTo g L₂) :
    RatSeqTendsTo (fun n ↦ f n * g n) (L₁ * L₂) := by
  intro ε hε
  have hB1 : 0 < |L₁| + 1 := by positivity
  have hB2 : 0 < |L₂| + 1 := by positivity
  obtain ⟨N₀, hN₀⟩ := hg 1 one_pos
  obtain ⟨N₁, hN₁⟩ := hf (ε / (2 * (|L₂| + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hg (ε / (2 * (|L₁| + 1))) (by positivity)
  refine ⟨max N₀ (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hgn : |g n| ≤ |L₂| + 1 := by
    have h1 := hN₀ n hn0
    have h2 : |g n| - |L₂| ≤ |g n - L₂| := abs_sub_abs_le_abs_sub (g n) L₂
    linarith
  have h1 := hN₁ n hn1
  have h2 := hN₂ n hn2
  have heq : f n * g n - L₁ * L₂ = (f n - L₁) * g n + L₁ * (g n - L₂) := by ring
  rw [heq]
  have hterm1 : |(f n - L₁) * g n| < ε / 2 := by
    rw [abs_mul]
    calc
      |f n - L₁| * |g n| ≤ |f n - L₁| * (|L₂| + 1) :=
        mul_le_mul_of_nonneg_left hgn (abs_nonneg _)
      _ < (ε / (2 * (|L₂| + 1))) * (|L₂| + 1) :=
        mul_lt_mul_of_pos_right h1 hB2
      _ = ε / 2 := by field_simp [hB2.ne']
  have hterm2 : |L₁ * (g n - L₂)| < ε / 2 := by
    rw [abs_mul]
    calc
      |L₁| * |g n - L₂| ≤ (|L₁| + 1) * |g n - L₂| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (|L₁| + 1) * (ε / (2 * (|L₁| + 1))) :=
        mul_lt_mul_of_pos_left h2 hB1
      _ = ε / 2 := by field_simp [hB1.ne']
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Termwise inverse of a sequence converging to a nonzero limit converges to the inverse limit. -/
theorem ratSeqTendsTo_inv {f : ℕ → ℚ} {L : ℚ} (hf : RatSeqTendsTo f L)
    (hL : L ≠ 0) : RatSeqTendsTo (fun n ↦ (f n)⁻¹) L⁻¹ := by
  intro ε hε
  have hLpos : 0 < |L| := abs_pos.mpr hL
  obtain ⟨N₁, hN₁⟩ := hf (|L| / 2) (half_pos hLpos)
  obtain ⟨N₂, hN₂⟩ := hf (ε * |L| ^ 2 / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn)
  have h2 := hN₂ n ((le_max_right _ _).trans hn)
  have hfn_ge : |L| / 2 < |f n| := by
    have htri : |L| - |f n| ≤ |f n - L| := by
      rw [abs_sub_comm]
      exact abs_sub_abs_le_abs_sub L (f n)
    linarith
  have hfn_ne : f n ≠ 0 := abs_pos.mp (lt_trans (half_pos hLpos) hfn_ge)
  have heq : (f n)⁻¹ - L⁻¹ = -(f n - L) / (f n * L) := by field_simp [hfn_ne, hL]; ring
  rw [heq, abs_div, abs_neg, abs_mul]
  have hdenom : |L| ^ 2 / 2 < |f n| * |L| := by
    calc
      |L| ^ 2 / 2 = (|L| / 2) * |L| := by ring
      _ < |f n| * |L| := mul_lt_mul_of_pos_right hfn_ge hLpos
  rw [div_lt_iff₀ (by positivity)]
  calc
    |f n - L| < ε * |L| ^ 2 / 2 := h2
    _ = ε * (|L| ^ 2 / 2) := by ring
    _ ≤ ε * (|f n| * |L|) := mul_le_mul_of_nonneg_left hdenom.le hε.le

/-- The sequence $n \mapsto (n + 1)^{-1}$ converges to $0$ in $\mathbb{Q}$. -/
theorem ratSeqTendsTo_invSucc : RatSeqTendsTo (fun n : ℕ ↦ ((n : ℚ) + 1)⁻¹) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [sub_zero, abs_of_pos (by positivity)]
  have hlt : ε⁻¹ < (n : ℚ) + 1 :=
    hN.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
  rw [inv_lt_comm₀ (by positivity) hε]
  exact hlt

/-- The commutative subring `convRatSeqSubring` of $\mathbb{N} \to \mathbb{Q}$ consisting of
convergent rational sequences. -/
def convRatSeqSubring : Subring (ℕ → ℚ) where
  carrier := {f : ℕ → ℚ | ∃ L : ℚ, RatSeqTendsTo f L}
  mul_mem' := fun ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ ↦ ⟨L₁ * L₂, ratSeqTendsTo_mul h₁ h₂⟩
  one_mem' := ⟨1, ratSeqTendsTo_const 1⟩
  add_mem' := fun ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ ↦ ⟨L₁ + L₂, ratSeqTendsTo_add h₁ h₂⟩
  zero_mem' := ⟨0, ratSeqTendsTo_const 0⟩
  neg_mem' := fun ⟨L, h⟩ ↦ ⟨-L, ratSeqTendsTo_neg h⟩

/-- The commutative ring of convergent rational sequences $\mathbb{N} \to \mathbb{Q}$. -/
abbrev ConvRatSeq : Type := convRatSeqSubring

namespace ConvRatSeq

/-- The unique rational limit of a convergent sequence $f \in \mathrm{ConvRatSeq}$. -/
noncomputable def lim (f : ConvRatSeq) : ℚ := Classical.choose f.2

/-- Specification of `ConvRatSeq.lim`: $f$ converges to `lim f`. -/
theorem tendsTo_lim (f : ConvRatSeq) : RatSeqTendsTo f.1 (lim f) :=
  Classical.choose_spec f.2

/-- Any limit of $f$ equals `lim f`. -/
theorem lim_eq_of_tendsTo {f : ConvRatSeq} {L : ℚ} (h : RatSeqTendsTo f.1 L) : lim f = L :=
  ratSeqTendsTo_unique (tendsTo_lim f) h

/-- The constant-sequence embedding $\mathbb{Q} \to \mathrm{ConvRatSeq}$. -/
def constHom : ℚ →+* ConvRatSeq where
  toFun c := ⟨fun _ ↦ c, c, ratSeqTendsTo_const c⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Evaluation at index $n \in \mathbb{N}$ as a ring homomorphism
$\mathrm{ConvRatSeq} \to \mathbb{Q}$. -/
def evalHom (n : ℕ) : ConvRatSeq →+* ℚ where
  toFun f := f.1 n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The limit functional $\lim : \mathrm{ConvRatSeq} \to \mathbb{Q}$ as a ring homomorphism. -/
noncomputable def limHom : ConvRatSeq →+* ℚ where
  toFun := lim
  map_one' := lim_eq_of_tendsTo (ratSeqTendsTo_const 1)
  map_mul' f g := lim_eq_of_tendsTo (ratSeqTendsTo_mul (tendsTo_lim f) (tendsTo_lim g))
  map_zero' := lim_eq_of_tendsTo (ratSeqTendsTo_const 0)
  map_add' f g := lim_eq_of_tendsTo (ratSeqTendsTo_add (tendsTo_lim f) (tendsTo_lim g))

/-- The $n$-th coordinate idempotent $e_n \in \mathrm{ConvRatSeq}$ ($e_n(n) = 1$, $0$ elsewhere). -/
def basisAt (n : ℕ) : ConvRatSeq :=
  ⟨fun k ↦ if k = n then 1 else 0, 0, fun ε hε ↦ ⟨n + 1, fun k hk ↦ by
    have hne : k ≠ n := by omega
    simpa [hne] using hε⟩⟩

/-- The strictly positive null sequence $n \mapsto (n + 1)^{-1} \in \mathrm{ConvRatSeq}$. -/
def invSucc : ConvRatSeq :=
  ⟨fun n ↦ ((n : ℚ) + 1)⁻¹, 0, ratSeqTendsTo_invSucc⟩

@[simp]
theorem lim_invSucc : lim invSucc = 0 :=
  lim_eq_of_tendsTo ratSeqTendsTo_invSucc

/-- The maximal ideal $M_n = \{f \in \mathrm{ConvRatSeq} \mid f(n) = 0\}$. -/
def maxAt (n : ℕ) : Ideal ConvRatSeq := RingHom.ker (evalHom n)

/-- The maximal ideal at infinity $M_\infty = \{f \in \mathrm{ConvRatSeq} \mid \lim f = 0\}$. -/
noncomputable def maxInfty : Ideal ConvRatSeq := RingHom.ker limHom

theorem mem_maxAt_iff {n : ℕ} {f : ConvRatSeq} : f ∈ maxAt n ↔ f.1 n = 0 := Iff.rfl

theorem mem_maxInfty_iff {f : ConvRatSeq} : f ∈ maxInfty ↔ lim f = 0 := Iff.rfl

theorem isMaximal_maxAt (n : ℕ) : IsMaximal (maxAt n) := by
  have hsurj : Function.Surjective (evalHom n) := fun q ↦ ⟨constHom q, rfl⟩
  exact isMaximal_iff_isCoatom.mpr (RingHom.ker_isMaximal_of_surjective (evalHom n) hsurj).out

theorem isMaximal_maxInfty : IsMaximal maxInfty := by
  have hsurj : Function.Surjective limHom := fun q ↦
    ⟨constHom q, lim_eq_of_tendsTo (ratSeqTendsTo_const q)⟩
  exact isMaximal_iff_isCoatom.mpr (RingHom.ker_isMaximal_of_surjective limHom hsurj).out

/-- Every maximal ideal of `ConvRatSeq` is either `maxInfty` or `maxAt n` for some
$n \in \mathbb{N}$. -/
theorem isMaximal_iff_eq_maxInfty_or_maxAt {M : Ideal ConvRatSeq} (hM : IsMaximal M) :
    M = maxInfty ∨ ∃ n : ℕ, M = maxAt n := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hMinf, hMfin⟩ := hnot
  have hne_inf : ¬ M ≤ maxInfty := fun h ↦
    hMinf (hM.2 maxInfty h isMaximal_maxInfty.1)
  have hne_fin : ∀ n : ℕ, ¬ M ≤ maxAt n := fun n h ↦
    hMfin n (hM.2 (maxAt n) h (isMaximal_maxAt n).1)
  have hex_inf : ∃ f ∈ M, lim f ≠ 0 := by
    by_contra h; push Not at h; exact hne_inf fun f hf ↦ h f hf
  obtain ⟨f, hfM, hflim⟩ := hex_inf
  have hpos_lim : 0 < |lim f| := abs_pos.mpr hflim
  obtain ⟨N, hN⟩ := tendsTo_lim f (|lim f| / 2) (half_pos hpos_lim)
  have hex_fin : ∀ k : ℕ, ∃ g ∈ M, g.1 k ≠ 0 := by
    intro k
    by_contra h; push Not at h; exact hne_fin k fun g hg ↦ h g hg
  choose g hgM hgk using hex_fin
  let h : ConvRatSeq := f ^ 2 + ∑ k ∈ Finset.range N, (g k) ^ 2
  have hhM : h ∈ M := Ideal.add_mem M (by rw [sq]; exact M.mul_mem_left f hfM)
    (Ideal.sum_mem M fun k _ ↦ by rw [sq]; exact M.mul_mem_left (g k) (hgM k))
  have hh_val : ∀ n : ℕ, h.1 n = (f.1 n) ^ 2 + ∑ k ∈ Finset.range N, ((g k).1 n) ^ 2 := by
    intro n
    change (f ^ 2 + ∑ k ∈ Finset.range N, g k ^ 2 : ConvRatSeq).1 n = _
    simp only [Subring.coe_add, Pi.add_apply, Subring.coe_pow, Pi.pow_apply]
    congr 1
    induction Finset.range N using Finset.induction with
    | empty => simp
    | insert a s has _ =>
      simp [Finset.sum_insert has]
  have hh_pos : ∀ n : ℕ, 0 < h.1 n := by
    intro n
    rw [hh_val n]
    by_cases hn : n < N
    · have hsum_pos : 0 < ∑ k ∈ Finset.range N, ((g k).1 n) ^ 2 := by
        have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
        have hterm : 0 < ((g n).1 n) ^ 2 := sq_pos_of_ne_zero (hgk n)
        have hle : ((g n).1 n) ^ 2 ≤ ∑ k ∈ Finset.range N, ((g k).1 n) ^ 2 :=
          Finset.single_le_sum (f := fun k ↦ ((g k).1 n) ^ 2) (fun k _ ↦ sq_nonneg _) hmem
        linarith
      have hsq_nn : 0 ≤ (f.1 n) ^ 2 := sq_nonneg _
      linarith
    · push Not at hn
      have h1 := hN n hn
      have htri : |lim f| - |f.1 n| ≤ |f.1 n - lim f| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (lim f) (f.1 n)
      have hfn_ne : f.1 n ≠ 0 := abs_pos.mp (by linarith)
      have hsq_pos : 0 < (f.1 n) ^ 2 := sq_pos_of_ne_zero hfn_ne
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ((g k).1 n) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
  have hh_lim_pos : 0 < lim h := by
    have heq : lim h = (lim f) ^ 2 + ∑ k ∈ Finset.range N, (lim (g k)) ^ 2 := by
      change limHom (f ^ 2 + ∑ k ∈ Finset.range N, g k ^ 2) = _
      simp [map_add, map_sum, map_pow, limHom]
    rw [heq]
    have hsq_pos : 0 < (lim f) ^ 2 := sq_pos_of_ne_zero hflim
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, (lim (g k)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  let hInv : ConvRatSeq := ⟨fun n ↦ (h.1 n)⁻¹, (lim h)⁻¹,
    ratSeqTendsTo_inv (tendsTo_lim h) hh_lim_pos.ne'⟩
  have hmul_one : h * hInv = 1 := by
    apply Subtype.ext
    funext n
    exact mul_inv_cancel₀ (hh_pos n).ne'
  have h1M : (1 : ConvRatSeq) ∈ M := hmul_one ▸ M.mul_mem_right hInv hhM
  exact hM.1.ne (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one)

/-- `Ideal ConvRatSeq` is semisimple ($\mathsf{j} = \bot$). -/
theorem isSemisimple_ideal_convRatSeq : IsSemisimple (Ideal ConvRatSeq) := by
  rw [isSemisimple_iff, eq_bot_iff]
  intro f hf
  apply Subtype.ext
  funext n
  have hle : jacobsonRadical (Ideal ConvRatSeq) ≤ maxAt n := sInf_le (isMaximal_maxAt n)
  exact hle hf

private theorem exists_isPrime_ge_and_disjoint_of_mul_closed {L : Type*}
    [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
    {a : L} {S : Set L} (hSne : S.Nonempty) (hSc : ∀ s ∈ S, IsCompactElement s)
    (hSmul : ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) (hSa : ∀ s ∈ S, ¬ s ≤ a) :
    ∃ p : L, IsPrime p ∧ a ≤ p ∧ ∀ s ∈ S, ¬ s ≤ p := by
  let Ω : Set L := {x : L | a ≤ x ∧ ∀ s ∈ S, ¬ s ≤ x}
  have hchain : ∀ c ⊆ Ω, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ Ω, ∀ z ∈ c, z ≤ ub := by
    intro c hcΩ hch y hy
    refine ⟨sSup c, ⟨(hcΩ hy).1.trans (le_sSup hy), ?_⟩, fun z hz ↦ le_sSup hz⟩
    intro s hs hle
    obtain ⟨x, hx, hsx⟩ :=
      (isCompactElement_iff_le_of_directed_sSup_le s).mp (hSc s hs) c ⟨y, hy⟩ hch.directedOn hle
    exact (hcΩ hx).2 s hs hsx
  obtain ⟨p, hap, hmax⟩ := zorn_le_nonempty₀ Ω hchain a ⟨le_rfl, hSa⟩
  refine ⟨p, ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_, fun x y hxy ↦ ?_⟩, hap, hmax.prop.2⟩
  · obtain ⟨s, hs⟩ := hSne
    exact hmax.prop.2 s hs (htop ▸ le_top)
  · by_contra hnot
    push Not at hnot
    obtain ⟨hxp, hyp⟩ := hnot
    have hx_ex : ∃ s ∈ S, s ≤ p ⊔ x := by
      by_contra h; push Not at h
      exact hxp (le_sup_right.trans
        (hmax.eq_of_le ⟨hap.trans le_sup_left, h⟩ le_sup_left).symm.le)
    have hy_ex : ∃ t ∈ S, t ≤ p ⊔ y := by
      by_contra h; push Not at h
      exact hyp (le_sup_right.trans
        (hmax.eq_of_le ⟨hap.trans le_sup_left, h⟩ le_sup_left).symm.le)
    obtain ⟨s, hsS, hsle⟩ := hx_ex
    obtain ⟨t, htS, htle⟩ := hy_ex
    have hst : s * t ≤ p := by
      calc
        s * t ≤ (p ⊔ x) * (p ⊔ y) := mul_le_mul hsle htle
        _ = (p ⊔ x) * p ⊔ (p ⊔ x) * y := Quantale.mul_sup_distrib
        _ = (p * p ⊔ x * p) ⊔ (p * y ⊔ x * y) := by
          rw [Quantale.sup_mul_distrib, Quantale.sup_mul_distrib]
        _ ≤ p := sup_le (sup_le (mul_le_left p p) (mul_le_right x p))
          (sup_le (mul_le_left p y) hxy)
    exact hmax.prop.2 (s * t) (hSmul s hsS t htS) hst

/-- **Erratum 1 (Lemma 3.2(6) counterexample)** and **Theorem 3.8 Zorn gap**:
in the semisimple, compactly generated multiplicative lattice `Ideal ConvRatSeq` (with compact
$\top$ and compact-product closure), $\bot$ is a $z$-element, yet there exists a minimal prime
element $P$ over $\bot$ which is not a $z$-element; moreover, $\{x \in \mathcal{Z} \mid x \le P\}$
has no maximal element. -/
theorem erratum_lemma3_2_6_counterexample :
    IsSemisimple (Ideal ConvRatSeq) ∧
    IsZElement (⊥ : Ideal ConvRatSeq) ∧
    ∃ P : Ideal ConvRatSeq,
      IsMinimalPrimeOver (⊥ : Ideal ConvRatSeq) P ∧
      ¬ IsZElement P ∧
      ¬ ∃ m : Ideal ConvRatSeq,
        Maximal (fun x : Ideal ConvRatSeq ↦ IsZElement x ∧ x ≤ P) m := by
  have hss := isSemisimple_ideal_convRatSeq
  have hbotz : IsZElement (⊥ : Ideal ConvRatSeq) := isZElement_bot_of_isSemisimple hss
  let S : Set (Ideal ConvRatSeq) :=
    {I : Ideal ConvRatSeq | ∃ f : ConvRatSeq, (∃ N : ℕ, ∀ n ≥ N, f.1 n ≠ 0) ∧ I = Ideal.span {f}}
  have hSne : S.Nonempty := ⟨⊤, 1, ⟨0, fun _ _ ↦ one_ne_zero⟩, Ideal.span_singleton_one.symm⟩
  have hSc : ∀ I ∈ S, IsCompactElement I := by
    rintro _ ⟨f, _, rfl⟩
    exact (Submodule.fg_iff_compact _).mp (Submodule.fg_span_singleton f)
  have hSmul : ∀ I₁ ∈ S, ∀ I₂ ∈ S, I₁ * I₂ ∈ S := by
    rintro _ ⟨f₁, ⟨N₁, hN₁⟩, rfl⟩ _ ⟨f₂, ⟨N₂, hN₂⟩, rfl⟩
    refine ⟨f₁ * f₂, ⟨max N₁ N₂, fun n hn ↦ mul_ne_zero (hN₁ n ((le_max_left _ _).trans hn))
      (hN₂ n ((le_max_right _ _).trans hn))⟩, Ideal.span_singleton_mul_span_singleton f₁ f₂⟩
  have hSbot : ∀ I ∈ S, ¬ I ≤ (⊥ : Ideal ConvRatSeq) := by
    rintro _ ⟨f, ⟨N, hN⟩, rfl⟩ hle
    have hf0 : f = 0 := Ideal.mem_bot.mp (hle (Ideal.subset_span rfl))
    exact hN N le_rfl (by simp [hf0])
  obtain ⟨P₀, hP₀, _, hP₀disj⟩ :=
    exists_isPrime_ge_and_disjoint_of_mul_closed hSne hSc hSmul hSbot
  obtain ⟨P, hPmin, hPP₀⟩ := exists_isMinimalPrimeOver_le hP₀ (bot_le : ⊥ ≤ P₀)
  have hPdisj : ∀ f : ConvRatSeq, (∃ N : ℕ, ∀ n ≥ N, f.1 n ≠ 0) → f ∉ P := by
    intro f hf hfP
    exact hP₀disj (Ideal.span {f}) ⟨f, hf, rfl⟩
      ((Ideal.span_singleton_le_iff_mem P).mpr hfP |>.trans hPP₀)
  have hbasis_mem : ∀ n : ℕ, basisAt n ∈ P := by
    intro n
    have h1sub : ∃ N : ℕ, ∀ k ≥ N, (1 - basisAt n).1 k ≠ 0 := by
      refine ⟨n + 1, fun k hk ↦ ?_⟩
      have hne : k ≠ n := by omega
      change (1 : ℚ) - (if k = n then 1 else 0) ≠ 0
      simp [hne]
    have hnot : 1 - basisAt n ∉ P := hPdisj _ h1sub
    have hprod : basisAt n * (1 - basisAt n) = 0 := by
      apply Subtype.ext; funext k
      change (if k = n then (1 : ℚ) else 0) * (1 - if k = n then 1 else 0) = 0
      by_cases hk : k = n <;> simp [hk]
    have hspan_le : Ideal.span {basisAt n} * Ideal.span {1 - basisAt n} ≤ P := by
      rw [Ideal.span_singleton_mul_span_singleton, hprod]
      simp
    rcases hPmin.1.2 _ _ hspan_le with h1 | h2
    · exact h1 (Ideal.subset_span rfl)
    · exact absurd (h2 (Ideal.subset_span rfl)) hnot
  have hPle_inf : P ≤ maxInfty := by
    intro f hfP
    by_contra hlim
    have hpos : 0 < |lim f| := abs_pos.mpr hlim
    obtain ⟨N, hN⟩ := tendsTo_lim f (|lim f| / 2) (half_pos hpos)
    refine hPdisj f ⟨N, fun n hn ↦ ?_⟩ hfP
    have h1 := hN n hn
    have htri : |lim f| - |f.1 n| ≤ |f.1 n - lim f| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (lim f) (f.1 n)
    exact abs_pos.mp (by linarith)
  have hmaxAbove_P : maxAbove P = {maxInfty} := by
    ext M
    simp only [mem_maxAbove_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hM, hPM⟩
      rcases isMaximal_iff_eq_maxInfty_or_maxAt hM with rfl | ⟨n, rfl⟩
      · rfl
      · exfalso
        have hmem : basisAt n ∈ maxAt n := hPM (hbasis_mem n)
        change (if n = n then (1 : ℚ) else 0) = 0 at hmem
        simp at hmem
    · rintro rfl
      exact ⟨isMaximal_maxInfty, hPle_inf⟩
  have hbasic_P : basicZ P = maxInfty := by
    rw [basicZ_def, hmaxAbove_P, sInf_singleton]
  have hinv_notP : invSucc ∉ P :=
    hPdisj invSucc ⟨0, fun n _ ↦ inv_ne_zero (by positivity)⟩
  have hinv_inf : invSucc ∈ maxInfty := lim_invSucc
  have hP_notz : ¬ IsZElement P := by
    intro hPz
    rw [isZElement_iff_basicZ_eq, hbasic_P] at hPz
    exact hinv_notP (hPz ▸ hinv_inf)
  have hno_max : ¬ ∃ m : Ideal ConvRatSeq,
      Maximal (fun x : Ideal ConvRatSeq ↦ IsZElement x ∧ x ≤ P) m := by
    rintro ⟨m, ⟨hmz, hmP⟩, hmax⟩
    let T : Set ℕ := {n : ℕ | m ≤ maxAt n}
    have hT_nonempty : T.Nonempty := by
      by_contra hTe
      rw [Set.not_nonempty_iff_eq_empty] at hTe
      have hinv_m : invSucc ∈ m := by
        rw [← isZElement_iff_basicZ_eq.mp hmz, basicZ_def]
        refine Ideal.mem_sInf.mpr fun M ⟨hM, hmM⟩ ↦ ?_
        rcases isMaximal_iff_eq_maxInfty_or_maxAt hM with rfl | ⟨n, rfl⟩
        · exact hinv_inf
        · exact False.elim (by
            have : n ∈ T := hmM
            rw [hTe] at this
            exact this)
      exact hinv_notP (hmP hinv_m)
    obtain ⟨n₀, hn₀T⟩ := hT_nonempty
    let y : Ideal ConvRatSeq := maxInfty ⊓ ⨅ n ∈ T \ {n₀}, maxAt n
    have hyz : IsZElement y :=
      (isZElement_of_isMaximal isMaximal_maxInfty).inf
        (isZElement_iInf fun n ↦
          isZElement_iInf fun _ ↦ isZElement_of_isMaximal (isMaximal_maxAt n))
    have hmy : m ≤ y := by
      refine le_inf (hmP.trans hPle_inf) ?_
      exact le_iInf fun n ↦ le_iInf fun hn ↦ hn.1
    have hyP : y ≤ P := by
      intro f hfy
      have h1 : f * basisAt n₀ ∈ P := P.mul_mem_left f (hbasis_mem n₀)
      have h2 : f * (1 - basisAt n₀) ∈ m := by
        rw [← isZElement_iff_basicZ_eq.mp hmz, basicZ_def]
        refine Ideal.mem_sInf.mpr fun M ⟨hM, hmM⟩ ↦ ?_
        rcases isMaximal_iff_eq_maxInfty_or_maxAt hM with rfl | ⟨n, rfl⟩
        · exact maxInfty.mul_mem_right _ hfy.1
        · by_cases hnn₀ : n = n₀
          · subst hnn₀
            change f.1 n * (1 - if n = n then (1 : ℚ) else 0) = 0
            simp
          · have hfn : f ∈ maxAt n := by
              have hle : y ≤ maxAt n :=
                inf_le_right.trans ((iInf_le _ n).trans (iInf_le _ ⟨hmM, hnn₀⟩))
              exact hle hfy
            exact (maxAt n).mul_mem_right _ hfn
      have hsum : f = f * basisAt n₀ + f * (1 - basisAt n₀) := by ring
      rw [hsum]
      exact P.add_mem h1 (hmP h2)
    have hmeq : m = y := le_antisymm hmy (hmax ⟨hyz, hyP⟩ hmy)
    have hbn_y : basisAt n₀ ∈ y := by
      refine ⟨?_, ?_⟩
      · change lim (basisAt n₀) = 0
        exact lim_eq_of_tendsTo (fun ε hε ↦ ⟨n₀ + 1, fun k hk ↦ by
          have hne : k ≠ n₀ := by omega
          simpa [basisAt, hne] using hε⟩)
      · change basisAt n₀ ∈ ⨅ n ∈ T \ {n₀}, maxAt n
        rw [Submodule.mem_iInf]
        intro n
        rw [Submodule.mem_iInf]
        intro hn
        have hne : n ≠ n₀ := hn.2
        change (if n = n₀ then (1 : ℚ) else 0) = 0
        simp [hne]
    have hbn_m : basisAt n₀ ∈ m := hmeq ▸ hbn_y
    have h0 : (basisAt n₀).1 n₀ = 0 := hn₀T hbn_m
    change (if n₀ = n₀ then (1 : ℚ) else 0) = 0 at h0
    simp at h0
  exact ⟨hss, hbotz, P, hPmin, hP_notz, hno_max⟩

/-- In `Ideal ConvRatSeq`, binary joins of $z$-elements are $z$-elements (condition (1) of
Proposition 4.6). -/
theorem isZElement_sup_ideal_convRatSeq {I J : Ideal ConvRatSeq}
    (hI : IsZElement I) (hJ : IsZElement J) : IsZElement (I ⊔ J) := by
  classical
  have hsymm : ∀ A B : Ideal ConvRatSeq, IsZElement A → IsZElement B →
      (A ≤ maxInfty → B ≤ maxInfty) → basicZ (A ⊔ B) ≤ A ⊔ B := by
    intro A B hA hB hcase f hf
    let K₁ : Set ℕ := {n : ℕ | A ≤ maxAt n}
    have hsup_at : ∀ n : ℕ, A ≤ maxAt n → B ≤ maxAt n → f.1 n = 0 := by
      intro n hnA hnB
      have hle : basicZ (A ⊔ B) ≤ maxAt n := sInf_le ⟨isMaximal_maxAt n, sup_le hnA hnB⟩
      exact hle hf
    by_cases hAinf : A ≤ maxInfty
    · have hBinf : B ≤ maxInfty := hcase hAinf
      have hflim : lim f = 0 := by
        have hle : basicZ (A ⊔ B) ≤ maxInfty := sInf_le ⟨isMaximal_maxInfty, sup_le hAinf hBinf⟩
        exact hle hf
      have hgtends : RatSeqTendsTo (fun n ↦ if n ∈ K₁ then 0 else f.1 n) 0 := by
        intro ε hε
        obtain ⟨N, hN⟩ := tendsTo_lim f ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        by_cases hnK : n ∈ K₁
        · simpa [hnK] using hε
        · simpa [hnK, hflim] using hN n hn
      have hhtends : RatSeqTendsTo (fun n ↦ if n ∈ K₁ then f.1 n else 0) 0 := by
        intro ε hε
        obtain ⟨N, hN⟩ := tendsTo_lim f ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        by_cases hnK : n ∈ K₁
        · simpa [hnK, hflim] using hN n hn
        · simpa [hnK] using hε
      let g : ConvRatSeq := ⟨fun n ↦ if n ∈ K₁ then 0 else f.1 n, 0, hgtends⟩
      let h : ConvRatSeq := ⟨fun n ↦ if n ∈ K₁ then f.1 n else 0, 0, hhtends⟩
      have hgA : g ∈ A := by
        rw [← isZElement_iff_basicZ_eq.mp hA, basicZ_def]
        refine Ideal.mem_sInf.mpr fun M ⟨hM, hAM⟩ ↦ ?_
        rcases isMaximal_iff_eq_maxInfty_or_maxAt hM with rfl | ⟨n, rfl⟩
        · exact lim_eq_of_tendsTo hgtends
        · change (if n ∈ K₁ then 0 else f.1 n) = 0
          simp [show n ∈ K₁ from hAM]
      have hhB : h ∈ B := by
        rw [← isZElement_iff_basicZ_eq.mp hB, basicZ_def]
        refine Ideal.mem_sInf.mpr fun M ⟨hM, hBM⟩ ↦ ?_
        rcases isMaximal_iff_eq_maxInfty_or_maxAt hM with rfl | ⟨n, rfl⟩
        · exact lim_eq_of_tendsTo hhtends
        · change (if n ∈ K₁ then f.1 n else 0) = 0
          by_cases hnK : n ∈ K₁
          · simp [hnK, hsup_at n hnK hBM]
          · simp [hnK]
      have hsum : f = g + h := by
        apply Subtype.ext; funext n
        change f.1 n = (if n ∈ K₁ then 0 else f.1 n) + (if n ∈ K₁ then f.1 n else 0)
        by_cases hnK : n ∈ K₁ <;> simp [hnK]
      rw [hsum]
      exact Submodule.add_mem_sup hgA hhB
    · have hK1_bdd : ∃ N : ℕ, ∀ n ≥ N, n ∉ K₁ := by
        have hex : ∃ u ∈ A, lim u ≠ 0 := by
          by_contra h; push Not at h; exact hAinf fun u hu ↦ h u hu
        obtain ⟨u, huA, hulim⟩ := hex
        have hpos : 0 < |lim u| := abs_pos.mpr hulim
        obtain ⟨N, hN⟩ := tendsTo_lim u (|lim u| / 2) (half_pos hpos)
        refine ⟨N, fun n hn hnK ↦ ?_⟩
        have hun : u.1 n = 0 := hnK huA
        have h1 := hN n hn
        rw [hun, zero_sub, abs_neg] at h1
        linarith
      obtain ⟨N, hN⟩ := hK1_bdd
      have hgtends : RatSeqTendsTo (fun n ↦ if n ∈ K₁ then 0 else f.1 n) (lim f) := by
        intro ε hε
        obtain ⟨M, hM⟩ := tendsTo_lim f ε hε
        refine ⟨max N M, fun n hn ↦ ?_⟩
        have hnotK : n ∉ K₁ := hN n ((le_max_left _ _).trans hn)
        simp only [hnotK, ↓reduceIte]
        exact hM n ((le_max_right _ _).trans hn)
      have hhtends : RatSeqTendsTo (fun n ↦ if n ∈ K₁ then f.1 n else 0) 0 := by
        intro ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hnotK : n ∉ K₁ := hN n hn
        simpa [hnotK] using hε
      let g : ConvRatSeq := ⟨fun n ↦ if n ∈ K₁ then 0 else f.1 n, lim f, hgtends⟩
      let h : ConvRatSeq := ⟨fun n ↦ if n ∈ K₁ then f.1 n else 0, 0, hhtends⟩
      have hgA : g ∈ A := by
        rw [← isZElement_iff_basicZ_eq.mp hA, basicZ_def]
        refine Ideal.mem_sInf.mpr fun M ⟨hM, hAM⟩ ↦ ?_
        rcases isMaximal_iff_eq_maxInfty_or_maxAt hM with rfl | ⟨n, rfl⟩
        · exact False.elim (hAinf hAM)
        · change (if n ∈ K₁ then 0 else f.1 n) = 0
          simp [show n ∈ K₁ from hAM]
      have hhB : h ∈ B := by
        rw [← isZElement_iff_basicZ_eq.mp hB, basicZ_def]
        refine Ideal.mem_sInf.mpr fun M ⟨hM, hBM⟩ ↦ ?_
        rcases isMaximal_iff_eq_maxInfty_or_maxAt hM with rfl | ⟨n, rfl⟩
        · exact lim_eq_of_tendsTo hhtends
        · change (if n ∈ K₁ then f.1 n else 0) = 0
          by_cases hnK : n ∈ K₁
          · simp [hnK, hsup_at n hnK hBM]
          · simp [hnK]
      have hsum : f = g + h := by
        apply Subtype.ext; funext n
        change f.1 n = (if n ∈ K₁ then 0 else f.1 n) + (if n ∈ K₁ then f.1 n else 0)
        by_cases hnK : n ∈ K₁ <;> simp [hnK]
      rw [hsum]
      exact Submodule.add_mem_sup hgA hhB
  rw [isZElement_iff_basicZ_eq]
  apply le_antisymm _ (le_basicZ _)
  by_cases hBinf : J ≤ maxInfty
  · exact hsymm I J hI hJ (fun _ ↦ hBinf)
  · rw [sup_comm]
    exact hsymm J I hJ hI (fun h ↦ False.elim (hBinf h))

/-- **Erratum 3 (Proposition 4.6, (1) ⇒ (3) counterexample)**: in `Ideal ConvRatSeq`,
binary joins of $z$-elements are always $z$-elements (so conditions (1) and (2) hold), yet there
exists a nonempty countable ascending chain of $z$-elements whose join is not a $z$-element
(so conditions (3) and (4) fail). -/
theorem erratum_prop4_2_counterexample :
    (∀ ⦃I J : Ideal ConvRatSeq⦄, IsZElement I → IsZElement J → IsZElement (I ⊔ J)) ∧
    (∃ a : ℕ → Ideal ConvRatSeq,
      Monotone a ∧ (∀ k, IsZElement (a k)) ∧ ¬ IsZElement (⨆ k, a k)) := by
  refine ⟨fun _ _ hI hJ ↦ isZElement_sup_ideal_convRatSeq hI hJ, ?_⟩
  let a : ℕ → Ideal ConvRatSeq := fun k ↦ ⨅ n : ℕ, ⨅ (_ : k ≤ n), maxAt n
  have ha_mono : Monotone a := fun k₁ k₂ h12 ↦
    le_iInf fun n ↦ le_iInf fun hn ↦ (iInf_le _ n).trans (iInf_le _ (h12.trans hn))
  have ha_z : ∀ k, IsZElement (a k) := fun k ↦
    isZElement_iInf fun n ↦ isZElement_iInf fun _ ↦ isZElement_of_isMaximal (isMaximal_maxAt n)
  refine ⟨a, ha_mono, ha_z, ?_⟩
  intro hz
  have hle_inf : ⨆ k, a k ≤ maxInfty := by
    refine iSup_le fun k f hf ↦ ?_
    exact lim_eq_of_tendsTo fun ε hε ↦ ⟨k, fun n hn ↦ by
      have hle : a k ≤ maxAt n := iInf₂_le n hn
      have hfn : f.1 n = 0 := hle hf
      simpa [hfn] using hε⟩
  have hmax_sup : maxAbove (⨆ k, a k) = {maxInfty} := by
    ext M
    simp only [mem_maxAbove_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hM, hleM⟩
      rcases isMaximal_iff_eq_maxInfty_or_maxAt hM with rfl | ⟨n, rfl⟩
      · rfl
      · exfalso
        have hbn : basisAt n ∈ a (n + 1) := by
          rw [Submodule.mem_iInf]
          intro m
          rw [Submodule.mem_iInf]
          intro hm
          change (if m = n then (1 : ℚ) else 0) = 0
          have hne : m ≠ n := by omega
          simp [hne]
        have hbn_M : basisAt n ∈ maxAt n := hleM ((le_iSup a (n + 1)) hbn)
        change (if n = n then (1 : ℚ) else 0) = 0 at hbn_M
        simp at hbn_M
    · rintro rfl
      exact ⟨isMaximal_maxInfty, hle_inf⟩
  have hinv_in : invSucc ∈ ⨆ k, a k := by
    have hbeq : basicZ (⨆ k, a k) = maxInfty := by
      rw [basicZ_def, hmax_sup, sInf_singleton]
    rw [← isZElement_iff_basicZ_eq.mp hz, hbeq]
    exact lim_invSucc
  have hmem_union : ∀ f ∈ ⨆ k, a k, ∃ k : ℕ, f ∈ a k := by
    intro f hf
    have hdir : Directed (· ≤ ·) a := fun i j ↦
      ⟨max i j, ha_mono (le_max_left i j), ha_mono (le_max_right i j)⟩
    exact (Submodule.mem_iSup_of_directed a hdir).mp hf
  obtain ⟨k, hk⟩ := hmem_union invSucc hinv_in
  have hle_k : a k ≤ maxAt k := iInf₂_le k le_rfl
  have hk0 : invSucc.1 k = 0 := hle_k hk
  have hpos : (0 : ℚ) < invSucc.1 k := by
    change (0 : ℚ) < ((k : ℚ) + 1)⁻¹
    positivity
  linarith

end ConvRatSeq

end ConvergentRatSeq

end Papers.arxiv_2405_11670
