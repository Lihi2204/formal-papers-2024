module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Primorial
public import Mathlib.RingTheory.Polynomial.Content
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Positivity

/-!
# Eisenstein Polynomial Invariants for Rooted Unlabelled and Labelled Trees

This module formalizes the algebraic core of arXiv:2408.10338:

1. **Eisenstein's criterion over `ℚ`** (`main.tex:247-253`): any nonconstant integer polynomial
   satisfying Eisenstein's divisibility conditions at a prime `p` is irreducible over `ℚ`
   (`irreducible_map_rat_of_eisenstein`), without assuming primitivity of the integer polynomial.
2. **Rooted labelled and unlabelled tree polynomials** (`main.tex:304-312`, `main.tex:405-414`):
   for any finite tree `T : SimpleGraph V` (`hT : T.IsTree`), root `r : V`, and labelling
   `ℓ : V → ℕ`, the polynomial `labelledTreePolyInt hT r ℓ v : ℤ[X]` (and its rational image
   `labelledTreePoly`) is defined inductively on subtree sizes, with the unlabelled specialization
   `treePolyInt` / `treePoly` using `ℓ = 0` (`p₀ = 2`).
3. **Degree, irreducibility, and completeness** (`main.tex:319-359`, `main.tex:420-452`):
   `natDegree_treePoly`, `irreducible_treePoly`, `treePoly_eq_iff_iso`,
   `natDegree_labelledTreePoly`, `irreducible_labelledTreePoly`, and
   `labelledTreePoly_eq_iff_iso`.
4. **Explicit evaluation bounds and Chinese Remainder completeness** (`main.tex:459-463`):
   polynomial upper bounds on `Nat.nth Nat.Prime`, Chebyshev lower bounds on `primorial`, and
   uniqueness of `labelledTreePolyInt` from its evaluations modulo primes `p ≤ P` at `0, …, n`.
-/

public section

namespace Papers.arxiv_2408_10338

open Polynomial SimpleGraph Finset

/-! ### Section 2: Eisenstein's Criterion over `ℚ` -/

/-- **Eisenstein's criterion over `ℚ`** (`main.tex:247-253`): if `Q ∈ ℤ[X]` has positive degree
and `p` is a prime such that `p ∤ Q.leadingCoeff`, `p ∣ Q.coeff i` for all `i < Q.natDegree`,
and `p ^ 2 ∤ Q.coeff 0`, then `Q` is irreducible over `ℚ`. -/
theorem irreducible_map_rat_of_eisenstein {Q : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hdeg : 0 < Q.natDegree) (hlead : ¬((p : ℤ) ∣ Q.leadingCoeff))
    (hcoeff : ∀ i < Q.natDegree, (p : ℤ) ∣ Q.coeff i)
    (h0 : ¬((p : ℤ) ^ 2 ∣ Q.coeff 0)) :
    Irreducible (Q.map (Int.castRingHom ℚ)) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hQne : Q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  have hfac : Q = C Q.content * Q.primPart := Q.eq_C_content_mul_primPart
  have hcont_ne : Q.content ≠ 0 := content_eq_zero_iff.not.mpr hQne
  have hdeg_eq : Q.primPart.natDegree = Q.natDegree := by
    rw [← natDegree_C_mul hcont_ne, ← hfac]
  have hlc_eq : Q.leadingCoeff = Q.content * Q.primPart.leadingCoeff := by
    conv_lhs => rw [hfac]
    rw [leadingCoeff_mul, leadingCoeff_C]
  have hcoeff_eq : ∀ i, Q.coeff i = Q.content * Q.primPart.coeff i := fun i => by
    conv_lhs => rw [hfac]
    rw [coeff_C_mul]
  have hp_ndvd_cont : ¬((p : ℤ) ∣ Q.content) := fun hd =>
    hlead (hlc_eq ▸ dvd_mul_of_dvd_left hd _)
  have hp_ndvd_lc : ¬((p : ℤ) ∣ Q.primPart.leadingCoeff) := fun hd =>
    hlead (hlc_eq ▸ dvd_mul_of_dvd_right hd _)
  have hP : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
  have hirr_prim : Irreducible Q.primPart := by
    refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ Q.isPrimitive_primPart
    · rwa [Ideal.mem_span_singleton]
    · intro i hi
      rw [Ideal.mem_span_singleton]
      have hi' : i < Q.natDegree := by
        rw [← hdeg_eq]
        rw [degree_eq_natDegree (primPart_ne_zero Q)] at hi
        exact WithBot.coe_lt_coe.mp hi
      rcases hpZ.dvd_or_dvd (hcoeff_eq i ▸ hcoeff i hi') with h | h
      · exact absurd h hp_ndvd_cont
      · exact h
    · rw [degree_eq_natDegree (primPart_ne_zero Q), hdeg_eq]
      exact WithBot.coe_lt_coe.mpr hdeg
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact fun hd => h0 (hcoeff_eq 0 ▸ dvd_mul_of_dvd_right hd _)
  have hirr_map : Irreducible (Q.primPart.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      Q.isPrimitive_primPart).mp hirr_prim
  have hQmap : Q.map (Int.castRingHom ℚ) =
      C (Q.content : ℚ) * Q.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C]
    rfl
  rw [hQmap]
  have hu : IsUnit (C (Q.content : ℚ) : ℚ[X]) :=
    isUnit_C.mpr (Ne.isUnit (Int.cast_ne_zero.mpr hcont_ne))
  exact (associated_unit_mul_left (Q.primPart.map (Int.castRingHom ℚ))
    (C (Q.content : ℚ)) hu).symm.irreducible hirr_map

/-- An Eisenstein integer polynomial with constant term equal to the prime `p` is primitive and
hence irreducible in `ℤ[X]`. -/
theorem isPrimitive_and_irreducible_int_of_eisenstein {Q : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hdeg : 0 < Q.natDegree) (hlead : ¬((p : ℤ) ∣ Q.leadingCoeff))
    (hcoeff : ∀ i < Q.natDegree, (p : ℤ) ∣ Q.coeff i) (h0 : Q.coeff 0 = (p : ℤ)) :
    Q.IsPrimitive ∧ Irreducible Q := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hQne : Q ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    omega
  have hprim : Q.IsPrimitive := by
    rw [isPrimitive_iff_content_eq_one]
    have hdvd0 : Q.content ∣ (p : ℤ) := h0 ▸ Q.content_dvd_coeff 0
    have hnat : Q.content.natAbs ∣ p := Int.natCast_dvd_natCast.mp (by simpa using hdvd0)
    rcases hp.eq_one_or_self_of_dvd _ hnat with h1 | hp'
    · rcases Int.natAbs_eq_iff.mp h1 with hpos | hneg
      · exact hpos
      · exfalso
        have hnorm := Q.normalize_content
        have hneg1 : normalize (-1 : ℤ) = 1 := by decide
        rw [hneg] at hnorm
        simp only [Nat.cast_one, hneg1] at hnorm
        omega
    · exfalso
      have hpdvd : (p : ℤ) ∣ Q.content := Int.natCast_dvd.mpr (by rw [hp'])
      exact hlead (hpdvd.trans (Q.content_dvd_coeff Q.natDegree))
  have hP : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hpZ.ne_zero).mpr hpZ
  refine ⟨hprim, Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hprim⟩
  · rwa [Ideal.mem_span_singleton]
  · intro i hi
    rw [Ideal.mem_span_singleton]
    rw [degree_eq_natDegree hQne] at hi
    exact hcoeff i (WithBot.coe_lt_coe.mp hi)
  · rw [degree_eq_natDegree hQne]
    exact WithBot.coe_lt_coe.mpr hdeg
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, h0]
    intro hd
    have hnat : p ^ 2 ∣ p := by exact_mod_cast hd
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hnat
    have := hp.two_le
    nlinarith

/-! ### Section 3 & 4: Rooted Tree Subtree Cardinalities and Polynomials -/

section RootedTreePoly

variable {V : Type*} [Finite V] {T : SimpleGraph V}

/-- The finite set of children of `v` in `(T, r)`. -/
noncomputable def childrenFinsetOf (hT : T.IsTree) (r v : V) : Finset V :=
  (Set.toFinite (hT.children r v)).toFinset

@[simp]
theorem mem_childrenFinsetOf_iff (hT : T.IsTree) (r v u : V) :
    u ∈ childrenFinsetOf hT r v ↔ hT.IsChild r v u := by
  simp [childrenFinsetOf]

/-- The number of vertices in the subtree `T_v` rooted at `v` within `(T, r)`. -/
@[expose]
noncomputable def subtreeCard (hT : T.IsTree) (r v : V) : ℕ :=
  (hT.sector r v).ncard

omit [Finite V] in
/-- `subtreeCard hT r v` equals the cardinality of the sector `hT.sector r v`. -/
theorem subtreeCard_eq_ncard (hT : T.IsTree) (r v : V) :
    subtreeCard hT r v = (hT.sector r v).ncard := by
  rfl

/-- Every subtree contains at least its own root `v`. -/
theorem subtreeCard_pos (hT : T.IsTree) (r v : V) : 0 < subtreeCard hT r v :=
  (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hT.isAncestor_refl r v⟩

omit [Finite V] in
/-- The subtree size at the root `r` equals `Nat.card V`. -/
theorem subtreeCard_root (hT : T.IsTree) (r : V) : subtreeCard hT r r = Nat.card V := by
  have huniv : hT.sector r r = Set.univ := by
    ext w
    exact ⟨fun _ => trivial, fun _ => hT.isAncestor_root r w⟩
  rw [subtreeCard, huniv, Set.ncard_univ]

/-- The subtree size at `v` equals `1` plus the sum of subtree sizes of its children. -/
theorem subtreeCard_eq_one_add_sum_children (hT : T.IsTree) (r v : V) :
    subtreeCard hT r v =
      1 + ∑ u ∈ childrenFinsetOf hT r v, subtreeCard hT r u := by
  classical
  have hmem : v ∈ hT.sector r v := hT.isAncestor_refl r v
  have hsplit : (hT.sector r v).ncard = 1 + (hT.sector r v \ {v}).ncard := by
    have h1 := Set.ncard_insert_of_notMem (s := hT.sector r v \ {v}) (a := v)
      (by simp) (Set.toFinite _)
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hmem] at h1
    omega
  rw [subtreeCard, hsplit]
  congr 1
  have heq := Nat.card_congr (hT.sigmaChildrenSectorEquiv r v)
  have hcard_eq : ∀ s : Set V, s.ncard = Nat.card s := fun s => by
    have hf := Set.toFinite s
    let _ : Fintype s := hf.fintype
    rw [Set.ncard_def, hf.encard_eq_coe_toFinset_card, ENat.toNat_natCast,
      Nat.card_eq_fintype_card, Set.Finite.card_toFinset]
  have hdiff : (hT.sector r v \ {v}).ncard =
      Nat.card {w : V // w ∈ hT.sector r v ∧ w ≠ v} := by
    have hset : hT.sector r v \ {v} = {w : V | w ∈ hT.sector r v ∧ w ≠ v} := by
      ext w; simp
    rw [hset, hcard_eq]
    rfl
  let _ : Fintype (hT.children r v) := Fintype.ofFinite _
  rw [hdiff, ← heq, Nat.card_sigma]
  calc ∑ c : hT.children r v, Nat.card (hT.sector r c.1)
      = ∑ c : childrenFinsetOf hT r v, subtreeCard hT r c.1 := by
        refine Finset.sum_equiv (Equiv.subtypeEquivRight fun x => by
          rw [mem_childrenFinsetOf_iff, hT.mem_children_iff])
          (fun _ => by simp) fun c _ => ?_
        exact (hcard_eq (hT.sector r c.1)).symm
    _ = ∑ u ∈ childrenFinsetOf hT r v, subtreeCard hT r u :=
        Finset.sum_coe_sort (childrenFinsetOf hT r v) (subtreeCard hT r)

/-- Every child of `v` has strictly smaller subtree size than `v`. -/
theorem subtreeCard_lt_of_isChild (hT : T.IsTree) (r : V) {v u : V}
    (hu : hT.IsChild r v u) : subtreeCard hT r u < subtreeCard hT r v := by
  rw [subtreeCard_eq_one_add_sum_children hT r v]
  have hmem : u ∈ childrenFinsetOf hT r v := (mem_childrenFinsetOf_iff hT r v u).mpr hu
  have hle : subtreeCard hT r u ≤ ∑ w ∈ childrenFinsetOf hT r v, subtreeCard hT r w :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  omega

/-- A vertex has subtree size `1` iff it is a leaf (has no children). -/
theorem subtreeCard_eq_one_iff_children_empty (hT : T.IsTree) (r v : V) :
    subtreeCard hT r v = 1 ↔ hT.children r v = ∅ := by
  rw [subtreeCard_eq_one_add_sum_children hT r v]
  constructor
  · intro h
    have hsum : ∑ u ∈ childrenFinsetOf hT r v, subtreeCard hT r u = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hsum
    ext u
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hu
    have hpos := subtreeCard_pos hT r u
    have := hsum u ((mem_childrenFinsetOf_iff hT r v u).mpr hu)
    omega
  · intro h
    have hempty : childrenFinsetOf hT r v = ∅ := by
      ext u
      simp [mem_childrenFinsetOf_iff, ← hT.mem_children_iff, h]
    simp [hempty]

/-- **Rooted labelled tree polynomial over `ℤ`** (`main.tex:405-414`):
for a leaf `v`, `C_v(x) = x + p_{ℓ(v)}`; for an internal node `v`,
`C_v(x) = x^{n_v} + p_{ℓ(v)} · x · ∏_{u child of v} C_u(x) + p_{ℓ(v)}`,
where `p_i = Nat.nth Nat.Prime i` is the `i`-th prime (`p_0 = 2`). -/
noncomputable def labelledTreePolyInt (hT : T.IsTree) (r : V) (ℓ : V → ℕ) (v : V) : ℤ[X] := by
  classical
  let ch : Finset V := childrenFinsetOf hT r v
  exact if ch = ∅ then
    X + C (Nat.nth Nat.Prime (ℓ v) : ℤ)
  else
    X ^ subtreeCard hT r v +
      C (Nat.nth Nat.Prime (ℓ v) : ℤ) * X *
        ∏ u : ch, labelledTreePolyInt hT r ℓ u.1 +
      C (Nat.nth Nat.Prime (ℓ v) : ℤ)
termination_by subtreeCard hT r v
decreasing_by
  exact subtreeCard_lt_of_isChild hT r ((mem_childrenFinsetOf_iff hT r v u.1).mp u.2)

/-- **Rooted labelled tree polynomial over `ℚ`** (`main.tex:405-414`). -/
noncomputable def labelledTreePoly (hT : T.IsTree) (r : V) (ℓ : V → ℕ) (v : V) : ℚ[X] :=
  (labelledTreePolyInt hT r ℓ v).map (Int.castRingHom ℚ)

/-- **Rooted unlabelled tree polynomial over `ℤ`** (`main.tex:304-312`, eq. `(1)`),
the specialization `ℓ = fun _ ↦ 0` where `p_0 = 2`. -/
noncomputable def treePolyInt (hT : T.IsTree) (r v : V) : ℤ[X] :=
  labelledTreePolyInt hT r (fun _ => 0) v

/-- **Rooted unlabelled tree polynomial over `ℚ`** (`main.tex:304-312`). -/
noncomputable def treePoly (hT : T.IsTree) (r v : V) : ℚ[X] :=
  labelledTreePoly hT r (fun _ => 0) v

/-- Unfolding `labelledTreePolyInt` at a leaf node (`hT.children r v = ∅`). -/
theorem labelledTreePolyInt_leaf (hT : T.IsTree) (r : V) (ℓ : V → ℕ) {v : V}
    (hv : hT.children r v = ∅) :
    labelledTreePolyInt hT r ℓ v = X + C (Nat.nth Nat.Prime (ℓ v) : ℤ) := by
  rw [labelledTreePolyInt.eq_def]
  have hch : childrenFinsetOf hT r v = ∅ := by
    ext u
    simp [mem_childrenFinsetOf_iff, ← hT.mem_children_iff, hv]
  simp [hch]

/-- Unfolding `labelledTreePolyInt` at an internal node (`(hT.children r v).Nonempty`). -/
theorem labelledTreePolyInt_internal (hT : T.IsTree) (r : V) (ℓ : V → ℕ) {v : V}
    (hv : (hT.children r v).Nonempty) :
    labelledTreePolyInt hT r ℓ v =
      X ^ subtreeCard hT r v +
        C (Nat.nth Nat.Prime (ℓ v) : ℤ) * X *
          ∏ u ∈ childrenFinsetOf hT r v, labelledTreePolyInt hT r ℓ u +
        C (Nat.nth Nat.Prime (ℓ v) : ℤ) := by
  rw [labelledTreePolyInt.eq_def]
  have hch : childrenFinsetOf hT r v ≠ ∅ := by
    rw [← Finset.nonempty_iff_ne_empty]
    obtain ⟨u, hu⟩ := hv
    exact ⟨u, (mem_childrenFinsetOf_iff hT r v u).mpr hu⟩
  simp only [hch, ↓reduceIte]
  rw [Finset.prod_coe_sort]

/-- Unfolding `treePolyInt` at a leaf node (`C_v(x) = x + 2`, `main.tex:309`). -/
theorem treePolyInt_leaf (hT : T.IsTree) (r : V) {v : V} (hv : hT.children r v = ∅) :
    treePolyInt hT r v = X + 2 := by
  rw [treePolyInt, labelledTreePolyInt_leaf hT r _ hv, Nat.nth_prime_zero_eq_two]
  simp

/-- Unfolding `treePolyInt` at an internal node (`main.tex:308`). -/
theorem treePolyInt_internal (hT : T.IsTree) (r : V) {v : V} (hv : (hT.children r v).Nonempty) :
    treePolyInt hT r v =
      X ^ subtreeCard hT r v +
        2 * X * ∏ u ∈ childrenFinsetOf hT r v, treePolyInt hT r u + 2 := by
  rw [treePolyInt, labelledTreePolyInt_internal hT r _ hv, Nat.nth_prime_zero_eq_two]
  simp [treePolyInt]

/-- Combined structural properties of `labelledTreePolyInt`: degree `n_v`, nonnegative
coefficients, positive leading coefficient congruent to `1` modulo `p_{ℓ(v)}`, constant term
`p_{ℓ(v)}`, and divisibility of all lower coefficients by `p_{ℓ(v)}`. -/
theorem labelledTreePolyInt_spec (hT : T.IsTree) (r : V) (ℓ : V → ℕ) (v : V) :
    (labelledTreePolyInt hT r ℓ v).natDegree = subtreeCard hT r v ∧
    0 < (labelledTreePolyInt hT r ℓ v).leadingCoeff ∧
    (∀ i, 0 ≤ (labelledTreePolyInt hT r ℓ v).coeff i) ∧
    (labelledTreePolyInt hT r ℓ v).coeff 0 = (Nat.nth Nat.Prime (ℓ v) : ℤ) ∧
    (∀ i < subtreeCard hT r v,
      (Nat.nth Nat.Prime (ℓ v) : ℤ) ∣ (labelledTreePolyInt hT r ℓ v).coeff i) ∧
    ¬((Nat.nth Nat.Prime (ℓ v) : ℤ) ∣ (labelledTreePolyInt hT r ℓ v).leadingCoeff) := by
  classical
  induction hsz : subtreeCard hT r v using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    set p : ℕ := Nat.nth Nat.Prime (ℓ v)
    have hp : p.Prime := Nat.prime_nth_prime (ℓ v)
    have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
    rcases Set.eq_empty_or_nonempty (hT.children r v) with hleaf | hint
    · have hm1 : m = 1 := by
        rw [← hsz]
        exact (subtreeCard_eq_one_iff_children_empty hT r v).mpr hleaf
      rw [labelledTreePolyInt_leaf hT r ℓ hleaf, hm1]
      have hdeg : (X + C (p : ℤ)).natDegree = 1 := natDegree_X_add_C (p : ℤ)
      have hlc : (X + C (p : ℤ)).leadingCoeff = 1 := by
        rw [leadingCoeff, hdeg, coeff_add, coeff_X_one, coeff_C_of_ne_zero (by omega), add_zero]
      refine ⟨hdeg, by change 0 < (X + C (p : ℤ)).leadingCoeff; omega, fun i => ?_, ?_,
        fun i hi => ?_, ?_⟩
      · rcases i with _ | _ | i
        · simp
        · simp
        · simp [coeff_X]
      · simp [p]
      · have hi0 : i = 0 := by omega
        subst hi0
        simp [p]
      · change ¬((p : ℤ) ∣ (X + C (p : ℤ)).leadingCoeff)
        rw [hlc]
        intro hd
        have h1 : p ∣ 1 := by exact_mod_cast hd
        exact hp.not_dvd_one h1
    · rw [labelledTreePolyInt_internal hT r ℓ hint]
      set ch : Finset V := childrenFinsetOf hT r v
      set P : ℤ[X] := ∏ u ∈ ch, labelledTreePolyInt hT r ℓ u
      have hchild : ∀ u ∈ ch,
          (labelledTreePolyInt hT r ℓ u).natDegree = subtreeCard hT r u ∧
          0 < (labelledTreePolyInt hT r ℓ u).leadingCoeff ∧
          (∀ i, 0 ≤ (labelledTreePolyInt hT r ℓ u).coeff i) := by
        intro u hu
        have hlt : subtreeCard hT r u < m := hsz ▸ subtreeCard_lt_of_isChild hT r
          ((mem_childrenFinsetOf_iff hT r v u).mp hu)
        have h := ih (subtreeCard hT r u) hlt u rfl
        exact ⟨h.1, h.2.1, h.2.2.1⟩
      have hP_deg : P.natDegree = ∑ u ∈ ch, subtreeCard hT r u := by
        rw [natDegree_prod _ _ fun u hu => by
          intro hz
          have hpos := (hchild u hu).2.1
          rw [hz, leadingCoeff_zero] at hpos
          omega]
        exact Finset.sum_congr rfl fun u hu => (hchild u hu).1
      have hP_lc : 0 < P.leadingCoeff := by
        rw [leadingCoeff_prod]
        exact Finset.prod_pos fun u hu => (hchild u hu).2.1
      have hP_nonneg : ∀ i, 0 ≤ P.coeff i := by
        have hprod_nn : ∀ (s : Finset V),
            (∀ u ∈ s, ∀ i, 0 ≤ (labelledTreePolyInt hT r ℓ u).coeff i) →
            ∀ i, 0 ≤ (∏ u ∈ s, labelledTreePolyInt hT r ℓ u).coeff i := by
          intro s hs
          induction s using Finset.induction_on with
          | empty =>
            intro i
            simp only [Finset.prod_empty, coeff_one]
            split_ifs <;> omega
          | insert a s ha ihs =>
            intro i
            rw [Finset.prod_insert ha, coeff_mul]
            refine Finset.sum_nonneg fun x _ =>
              mul_nonneg (hs a (Finset.mem_insert_self a s) x.1)
                (ihs (fun u hu => hs u (Finset.mem_insert_of_mem hu)) x.2)
        exact hprod_nn ch fun u hu => (hchild u hu).2.2
      have hnv : subtreeCard hT r v = 1 + P.natDegree := by
        rw [subtreeCard_eq_one_add_sum_children hT r v, hP_deg]
      have hnv_ge2 : 2 ≤ subtreeCard hT r v := by
        obtain ⟨u, hu⟩ := hint
        have h1 := subtreeCard_pos hT r u
        have h2 := subtreeCard_lt_of_isChild hT r hu
        omega
      set Q : ℤ[X] := X ^ subtreeCard hT r v + C (p : ℤ) * X * P + C (p : ℤ)
      have hcoeff_Q : ∀ i, Q.coeff i =
          (if i = subtreeCard hT r v then 1 else 0) +
          (if i = 0 then 0 else (p : ℤ) * P.coeff (i - 1)) +
          (if i = 0 then (p : ℤ) else 0) := by
        intro i
        simp only [Q, coeff_add, coeff_X_pow, mul_assoc, coeff_C_mul, coeff_C]
        cases i with
        | zero => simp
        | succ k => simp
      have hQ_top : Q.coeff (subtreeCard hT r v) = 1 + (p : ℤ) * P.leadingCoeff := by
        rw [hcoeff_Q]
        have hne : subtreeCard hT r v ≠ 0 := by omega
        have hsub : subtreeCard hT r v - 1 = P.natDegree := by omega
        simp only [↓reduceIte, hne, hsub, add_zero]
        rw [leadingCoeff]
      have hQ_gt : ∀ i, subtreeCard hT r v < i → Q.coeff i = 0 := by
        intro i hi
        rw [hcoeff_Q]
        have hne0 : i ≠ 0 := by omega
        have hnev : i ≠ subtreeCard hT r v := by omega
        have hP0 : P.coeff (i - 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hne0, hnev, hP0]
      have hQ_deg : Q.natDegree = subtreeCard hT r v := by
        apply le_antisymm
        · rw [natDegree_le_iff_coeff_eq_zero]
          exact hQ_gt
        · apply le_natDegree_of_ne_zero
          rw [hQ_top]
          nlinarith
      have hQ_lc : Q.leadingCoeff = 1 + (p : ℤ) * P.leadingCoeff := by
        rw [leadingCoeff, hQ_deg, hQ_top]
      refine ⟨hQ_deg.trans hsz, ?_, fun i => ?_, ?_, fun i hi => ?_, ?_⟩
      · rw [hQ_lc]; nlinarith
      · rw [hcoeff_Q]
        have h1 : (0 : ℤ) ≤ if i = subtreeCard hT r v then 1 else 0 := by split_ifs <;> omega
        have h2 : (0 : ℤ) ≤ if i = 0 then 0 else (p : ℤ) * P.coeff (i - 1) := by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg hp_pos.le (hP_nonneg _)
        have h3 : (0 : ℤ) ≤ if i = 0 then (p : ℤ) else 0 := by split_ifs <;> omega
        linarith
      · rw [hcoeff_Q]
        have hne : (0 : ℕ) ≠ subtreeCard hT r v := by omega
        simp [hne]
      · rw [hcoeff_Q]
        have hne : i ≠ subtreeCard hT r v := by omega
        simp only [hne, ↓reduceIte, zero_add]
        split_ifs
        · simp
        · rw [add_zero]
          exact dvd_mul_right _ _
      · rw [hQ_lc]
        intro hd
        have hd1 : (p : ℤ) ∣ 1 := (dvd_add_left (dvd_mul_right (p : ℤ) P.leadingCoeff)).mp hd
        have h1 : p ∣ 1 := by exact_mod_cast hd1
        exact hp.not_dvd_one h1

/-- **Proposition 1 (labelled generalization)** (`main.tex:319-322`, `main.tex:424`):
for every vertex `v`, `labelledTreePoly hT r ℓ v` has degree equal to `subtreeCard hT r v`. -/
theorem natDegree_labelledTreePoly (hT : T.IsTree) (r : V) (ℓ : V → ℕ) (v : V) :
    (labelledTreePoly hT r ℓ v).natDegree = subtreeCard hT r v := by
  rw [labelledTreePoly, natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]
  exact (labelledTreePolyInt_spec hT r ℓ v).1

/-- **Proposition 1** (`main.tex:319-322`): for every vertex `v` of `T`, the unlabelled tree
polynomial `treePoly hT r v` has degree `n_v = subtreeCard hT r v` over `ℚ`. -/
theorem natDegree_treePoly (hT : T.IsTree) (r v : V) :
    (treePoly hT r v).natDegree = subtreeCard hT r v :=
  natDegree_labelledTreePoly hT r (fun _ => 0) v

/-- Every `labelledTreePolyInt hT r ℓ v` is primitive and irreducible in `ℤ[X]`. -/
theorem isPrimitive_and_irreducible_labelledTreePolyInt (hT : T.IsTree) (r : V) (ℓ : V → ℕ)
    (v : V) :
    (labelledTreePolyInt hT r ℓ v).IsPrimitive ∧ Irreducible (labelledTreePolyInt hT r ℓ v) := by
  have h := labelledTreePolyInt_spec hT r ℓ v
  exact isPrimitive_and_irreducible_int_of_eisenstein (Nat.prime_nth_prime (ℓ v))
    (h.1 ▸ subtreeCard_pos hT r v) h.2.2.2.2.2 (fun i hi => h.2.2.2.2.1 i (h.1 ▸ hi)) h.2.2.2.1

/-- **Lemma 4 (`lem:labIrr`, `main.tex:420-432`)**: for every vertex `v` of a rooted labelled
tree `(T, r, ℓ)`, the polynomial `C_v(x)` is irreducible over `ℚ`. -/
theorem irreducible_labelledTreePoly (hT : T.IsTree) (r : V) (ℓ : V → ℕ) (v : V) :
    Irreducible (labelledTreePoly hT r ℓ v) := by
  have h := isPrimitive_and_irreducible_labelledTreePolyInt hT r ℓ v
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast h.1).mp h.2

/-- **Lemma 2 (`lem:CIrred`, `main.tex:325-335`)**: for every vertex `v` of a rooted tree
`(T, r)`, the polynomial `C_v(x)` is irreducible over `ℚ`. -/
theorem irreducible_treePoly (hT : T.IsTree) (r v : V) :
    Irreducible (treePoly hT r v) :=
  irreducible_labelledTreePoly hT r (fun _ => 0) v

end RootedTreePoly

/-! ### Completeness of `C_r(x)` as a Rooted Tree Invariant -/

/-- Two integer polynomials with positive leading coefficients are associated in `ℤ[X]` iff they
are equal. -/
private theorem eq_of_associated_of_leadingCoeff_pos {f g : ℤ[X]}
    (hf : 0 < f.leadingCoeff) (hg : 0 < g.leadingCoeff) (ha : Associated f g) : f = g := by
  obtain ⟨u, rfl⟩ := ha
  have hu : IsUnit (u : ℤ[X]) := u.isUnit
  rw [Polynomial.isUnit_iff] at hu
  obtain ⟨c, hc, hcu⟩ := hu
  rw [← hcu] at hg ⊢
  rw [leadingCoeff_mul, leadingCoeff_C] at hg
  rcases Int.isUnit_iff.mp hc with rfl | rfl
  · simp
  · nlinarith

/-- Two multisets of integer polynomials with positive leading coefficients that are pointwise
associated must be equal. -/
private theorem multiset_eq_of_rel_associated {s t : Multiset ℤ[X]}
    (hs : ∀ f ∈ s, 0 < f.leadingCoeff) (ht : ∀ g ∈ t, 0 < g.leadingCoeff)
    (hrel : Multiset.Rel Associated s t) : s = t := by
  induction hrel with
  | zero => rfl
  | cons hab _ ih =>
    have heq := eq_of_associated_of_leadingCoeff_pos
      (hs _ (Multiset.mem_cons_self _ _)) (ht _ (Multiset.mem_cons_self _ _)) hab
    rw [heq, ih (fun f hf => hs f (Multiset.mem_cons_of_mem hf))
      (fun g hg => ht g (Multiset.mem_cons_of_mem hg))]

/-- Multiset uniqueness of irreducible factorizations of `labelledTreePolyInt` products in
`ℤ[X]`. -/
private theorem multiset_map_eq_of_prod_labelledTreePolyInt_eq
    {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r₁ : V₁) (r₂ : V₂)
    (ℓ₁ : V₁ → ℕ) (ℓ₂ : V₂ → ℕ) (s₁ : Finset V₁) (s₂ : Finset V₂)
    (hprod : ∏ u ∈ s₁, labelledTreePolyInt hT₁ r₁ ℓ₁ u =
      ∏ u ∈ s₂, labelledTreePolyInt hT₂ r₂ ℓ₂ u) :
    s₁.val.map (labelledTreePolyInt hT₁ r₁ ℓ₁) =
      s₂.val.map (labelledTreePolyInt hT₂ r₂ ℓ₂) := by
  have hrel : Multiset.Rel Associated
      (s₁.val.map (labelledTreePolyInt hT₁ r₁ ℓ₁))
      (s₂.val.map (labelledTreePolyInt hT₂ r₂ ℓ₂)) := by
    refine UniqueFactorizationMonoid.factors_unique
      (f := s₁.val.map (labelledTreePolyInt hT₁ r₁ ℓ₁))
      (g := s₂.val.map (labelledTreePolyInt hT₂ r₂ ℓ₂)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hp
      exact (isPrimitive_and_irreducible_labelledTreePolyInt hT₁ r₁ ℓ₁ u).2
    · intro p hp
      obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hp
      exact (isPrimitive_and_irreducible_labelledTreePolyInt hT₂ r₂ ℓ₂ u).2
    · rw [show (s₁.val.map (labelledTreePolyInt hT₁ r₁ ℓ₁)).prod =
            ∏ u ∈ s₁, labelledTreePolyInt hT₁ r₁ ℓ₁ u from rfl,
          show (s₂.val.map (labelledTreePolyInt hT₂ r₂ ℓ₂)).prod =
            ∏ u ∈ s₂, labelledTreePolyInt hT₂ r₂ ℓ₂ u from rfl, hprod]
      exact Associated.refl _
  refine multiset_eq_of_rel_associated ?_ ?_ hrel
  · intro f hf
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hf
    exact (labelledTreePolyInt_spec hT₁ r₁ ℓ₁ u).2.1
  · intro g hg
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hg
    exact (labelledTreePolyInt_spec hT₂ r₂ ℓ₂ u).2.1

/-- If two finsets have the same multiset image under `f` and `g`, there is a bijection between
them matching `f` with `g`. -/
private theorem exists_equiv_of_multiset_map_eq {α β γ : Type*}
    {s : Finset α} {t : Finset β} {f : α → γ} {g : β → γ}
    (h : s.val.map f = t.val.map g) :
    ∃ e : s ≃ t, ∀ x : s, f x.1 = g (e x).1 := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have ht : t = ∅ := by
      have hm : t.card = 0 := by
        have h1 : (t.val.map g).card = 0 := by rw [← h]; simp
        simpa [Multiset.card_map] using h1
      exact Finset.card_eq_zero.mp hm
    subst ht
    exact ⟨Equiv.equivOfIsEmpty _ _, fun x => (Finset.notMem_empty _ x.2).elim⟩
  | @insert a s ha ih =>
    have hmem : f a ∈ t.val.map g := by
      rw [← h]
      exact Multiset.mem_map_of_mem f (Finset.mem_insert_self a s)
    obtain ⟨b, hb, hgab⟩ := Multiset.mem_map.mp hmem
    have hcons : t.val = b ::ₘ (t.erase b).val := (Multiset.cons_erase hb).symm
    have hsub : s.val.map f = (t.erase b).val.map g := by
      have h1 : f a ::ₘ s.val.map f = g b ::ₘ (t.erase b).val.map g := by
        rw [← Multiset.map_cons, ← Finset.insert_val_of_notMem ha, h, hcons, Multiset.map_cons]
      rw [hgab] at h1
      exact (Multiset.cons_inj_right _).mp h1
    obtain ⟨e', he'⟩ := ih hsub
    refine ⟨{
      toFun := fun x =>
        if hx : x.1 = a then ⟨b, hb⟩
        else ⟨(e' ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 hx⟩).1,
              Finset.mem_of_mem_erase (e' ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 hx⟩).2⟩
      invFun := fun y =>
        if hy : y.1 = b then ⟨a, Finset.mem_insert_self a s⟩
        else ⟨(e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1,
              Finset.mem_insert_of_mem (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2⟩
      left_inv := fun x => by
        by_cases hx : x.1 = a
        · ext; simp [hx]
        · have hne : (e' ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 hx⟩).1 ≠ b :=
            (Finset.mem_erase.mp (e' ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 hx⟩).2).1
          ext
          simp [hx, hne]
      right_inv := fun y => by
        by_cases hy : y.1 = b
        · ext; simp [hy]
        · have hne : (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1 ≠ a := by
            intro h'
            exact ha (h' ▸ (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2)
          ext
          simp [hy, hne]
    }, fun x => by
      by_cases hx : x.1 = a
      · simp [hx, hgab]
      · simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte]
        exact he' ⟨x.1, Finset.mem_of_mem_insert_of_ne x.2 hx⟩⟩

/-- Graph isomorphisms do not increase graph distances. -/
private theorem iso_dist_le {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.Connected) (φ : T₁ ≃g T₂) (a b : V₁) : T₂.dist (φ a) (φ b) ≤ T₁.dist a b := by
  obtain ⟨p, hp⟩ := hT₁.exists_walk_length_eq_dist a b
  exact (SimpleGraph.dist_le (p.map φ.toHom)).trans_eq (by simp [hp])

/-- Graph isomorphisms preserve graph distances. -/
private theorem iso_map_dist {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.Connected) (φ : T₁ ≃g T₂) (a b : V₁) : T₂.dist (φ a) (φ b) = T₁.dist a b := by
  have : Nonempty V₂ := ⟨φ a⟩
  have hT₂ : T₂.Connected :=
    ⟨fun x y => by
      obtain ⟨p⟩ := hT₁ (φ.symm x) (φ.symm y)
      exact ⟨(p.map φ.toHom).copy (φ.apply_symm_apply x) (φ.apply_symm_apply y)⟩⟩
  refine le_antisymm (iso_dist_le hT₁ φ a b) ?_
  have h := iso_dist_le hT₂ φ.symm (φ a) (φ b)
  simp only [RelIso.symm_apply_apply] at h
  exact h

/-- Any graph isomorphism between rooted trees preserves ancestors, children, and subtree sizes,
and therefore preserves `labelledTreePolyInt`. -/
theorem labelledTreePolyInt_map_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) {r₁ : V₁} {r₂ : V₂}
    {ℓ₁ : V₁ → ℕ} {ℓ₂ : V₂ → ℕ} (φ : T₁ ≃g T₂) (hroot : φ r₁ = r₂)
    (hlab : ∀ v, ℓ₂ (φ v) = ℓ₁ v) (v : V₁) :
    labelledTreePolyInt hT₂ r₂ ℓ₂ (φ v) = labelledTreePolyInt hT₁ r₁ ℓ₁ v := by
  classical
  have hdist : ∀ a b : V₁, T₂.dist (φ a) (φ b) = T₁.dist a b :=
    iso_map_dist hT₁.connected φ
  have hanc : ∀ u w : V₁, hT₂.IsAncestor r₂ (φ u) (φ w) ↔ hT₁.IsAncestor r₁ u w := by
    intro u w
    rw [hT₂.isAncestor_iff_dist_add_dist_eq, hT₁.isAncestor_iff_dist_add_dist_eq, ← hroot,
      hdist, hdist, hdist]
  have hch_iff : ∀ u w : V₁, hT₂.IsChild r₂ (φ u) (φ w) ↔ hT₁.IsChild r₁ u w := by
    intro u w
    rw [hT₂.isChild_def, hT₁.isChild_def, φ.map_adj_iff, hanc]
  have hsec_eq : ∀ u : V₁, subtreeCard hT₂ r₂ (φ u) = subtreeCard hT₁ r₁ u := by
    intro u
    rw [subtreeCard, subtreeCard]
    have himg : φ '' hT₁.sector r₁ u = hT₂.sector r₂ (φ u) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (hanc u x).mpr hx
      · intro hy
        refine ⟨φ.symm y, (hanc u (φ.symm y)).mp ?_, φ.apply_symm_apply y⟩
        simpa [φ.apply_symm_apply] using hy
    rw [← himg, Set.ncard_image_of_injective _ φ.injective]
  have hch_img : ∀ u : V₁, (childrenFinsetOf hT₁ r₁ u).image φ = childrenFinsetOf hT₂ r₂ (φ u) := by
    intro u
    ext y
    simp only [Finset.mem_image, mem_childrenFinsetOf_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hch_iff u x).mpr hx
    · intro hy
      refine ⟨φ.symm y, (hch_iff u (φ.symm y)).mp ?_, φ.apply_symm_apply y⟩
      simpa [φ.apply_symm_apply] using hy
  induction hsz : subtreeCard hT₁ r₁ v using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    rcases Set.eq_empty_or_nonempty (hT₁.children r₁ v) with hleaf | hint
    · have hleaf₂ : hT₂.children r₂ (φ v) = ∅ := by
        ext y
        simp only [Set.mem_empty_iff_false, iff_false, hT₂.mem_children_iff]
        intro hy
        have hx : hT₁.IsChild r₁ v (φ.symm y) :=
          (hch_iff v (φ.symm y)).mp (by simpa [φ.apply_symm_apply] using hy)
        have hmem : φ.symm y ∈ hT₁.children r₁ v := hx
        rw [hleaf] at hmem
        exact hmem
      rw [labelledTreePolyInt_leaf hT₂ r₂ ℓ₂ hleaf₂, labelledTreePolyInt_leaf hT₁ r₁ ℓ₁ hleaf,
        hlab v]
    · have hint₂ : (hT₂.children r₂ (φ v)).Nonempty := by
        obtain ⟨u, hu⟩ := hint
        exact ⟨φ u, (hch_iff v u).mpr hu⟩
      rw [labelledTreePolyInt_internal hT₂ r₂ ℓ₂ hint₂,
        labelledTreePolyInt_internal hT₁ r₁ ℓ₁ hint, hsec_eq v, hlab v, ← hch_img v,
        Finset.prod_image (fun a _ b _ hab => φ.injective hab)]
      have hprod : ∏ u ∈ childrenFinsetOf hT₁ r₁ v, labelledTreePolyInt hT₂ r₂ ℓ₂ (φ u) =
          ∏ u ∈ childrenFinsetOf hT₁ r₁ v, labelledTreePolyInt hT₁ r₁ ℓ₁ u :=
        Finset.prod_congr rfl fun u hu => by
          have hlt : subtreeCard hT₁ r₁ u < m :=
            hsz ▸ subtreeCard_lt_of_isChild hT₁ r₁ ((mem_childrenFinsetOf_iff hT₁ r₁ v u).mp hu)
          exact ih (subtreeCard hT₁ r₁ u) hlt u rfl
      rw [hprod]

/-- Adjacency inside a subtree `sector r v` either joins `v` to one of its children, or joins two
vertices lying in the same child's subtree. -/
private theorem adj_in_sector_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (r v : V)
    {x y : V} (_hx : x ∈ hT.sector r v) (hy : y ∈ hT.sector r v) :
    (x = v → (T.Adj x y ↔ y ∈ hT.children r v)) ∧
    (∀ c₁ c₂, hT.IsChild r v c₁ → hT.IsChild r v c₂ →
      x ∈ hT.sector r c₁ → y ∈ hT.sector r c₂ → T.Adj x y → c₁ = c₂) := by
  refine ⟨fun hxv => ?_, fun c₁ c₂ hc₁ hc₂ hxc₁ hyc₂ hadj => ?_⟩
  · subst hxv
    rw [hT.mem_children_iff, hT.adj_iff_isChild_or_isChild (o := r)]
    constructor
    · rintro (h | h)
      · exact h
      · exfalso
        exact h.ne (hT.isAncestor_antisymm hy h.isAncestor).symm
    · exact Or.inl
  · by_contra hne
    have hdisj := hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne
    rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hxy | hyx
    · have hy1 : y ∈ hT.sector r c₁ := hT.isAncestor_trans hxc₁ hxy.isAncestor
      exact Set.disjoint_left.mp hdisj hy1 hyc₂
    · have hx2 : x ∈ hT.sector r c₂ := hT.isAncestor_trans hyc₂ hyx.isAncestor
      exact Set.disjoint_left.mp hdisj hxc₁ hx2

/-- Structural induction proving that equal `labelledTreePolyInt` polynomials at vertices `v₁, v₂`
yield a root- and label-preserving isomorphism of their subtrees `sector r₁ v₁ ≃ sector r₂ v₂`. -/
private theorem exists_sector_iso_of_labelledTreePolyInt_eq
    {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r₁ : V₁) (r₂ : V₂)
    (ℓ₁ : V₁ → ℕ) (ℓ₂ : V₂ → ℕ) :
    ∀ n (v₁ : V₁) (v₂ : V₂), subtreeCard hT₁ r₁ v₁ = n →
      labelledTreePolyInt hT₁ r₁ ℓ₁ v₁ = labelledTreePolyInt hT₂ r₂ ℓ₂ v₂ →
      ∃ e : hT₁.sector r₁ v₁ ≃ hT₂.sector r₂ v₂,
        e ⟨v₁, hT₁.isAncestor_refl r₁ v₁⟩ = ⟨v₂, hT₂.isAncestor_refl r₂ v₂⟩ ∧
        (∀ x y, T₂.Adj (e x).1 (e y).1 ↔ T₁.Adj x.1 y.1) ∧
        (∀ x, ℓ₂ (e x).1 = ℓ₁ x.1) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v₁ v₂ hsz hpoly
    have hspec₁ := labelledTreePolyInt_spec hT₁ r₁ ℓ₁ v₁
    have hspec₂ := labelledTreePolyInt_spec hT₂ r₂ ℓ₂ v₂
    have hdeg_eq : subtreeCard hT₁ r₁ v₁ = subtreeCard hT₂ r₂ v₂ := by
      rw [← hspec₁.1, ← hspec₂.1, hpoly]
    have hprime_eq : Nat.nth Nat.Prime (ℓ₁ v₁) = Nat.nth Nat.Prime (ℓ₂ v₂) := by
      have hc0 := congrArg (fun P => P.coeff 0) hpoly
      rw [hspec₁.2.2.2.1, hspec₂.2.2.2.1] at hc0
      exact_mod_cast hc0
    have hlab_eq : ℓ₁ v₁ = ℓ₂ v₂ :=
      Nat.nth_injective Nat.infinite_setOfPred_prime hprime_eq
    rcases Set.eq_empty_or_nonempty (hT₁.children r₁ v₁) with hleaf₁ | hint₁
    · have hsz1 : subtreeCard hT₁ r₁ v₁ = 1 :=
        (subtreeCard_eq_one_iff_children_empty hT₁ r₁ v₁).mpr hleaf₁
      have hleaf₂ : hT₂.children r₂ v₂ = ∅ :=
        (subtreeCard_eq_one_iff_children_empty hT₂ r₂ v₂).mp (hdeg_eq.symm.trans hsz1)
      have hsec₁ : ∀ x : hT₁.sector r₁ v₁, x.1 = v₁ := fun x => by
        obtain ⟨x, hx⟩ := x
        rw [hT₁.sector_eq_insert_biUnion_children, hleaf₁] at hx
        simpa using hx
      have hsec₂ : ∀ y : hT₂.sector r₂ v₂, y.1 = v₂ := fun y => by
        obtain ⟨y, hy⟩ := y
        rw [hT₂.sector_eq_insert_biUnion_children, hleaf₂] at hy
        simpa using hy
      refine ⟨{
        toFun := fun _ => ⟨v₂, hT₂.isAncestor_refl r₂ v₂⟩
        invFun := fun _ => ⟨v₁, hT₁.isAncestor_refl r₁ v₁⟩
        left_inv := fun x => Subtype.ext (hsec₁ x).symm
        right_inv := fun y => Subtype.ext (hsec₂ y).symm
      }, rfl, fun x y => by
        simp [hsec₁ x, hsec₁ y], fun x => by
        simp [hsec₁ x, hlab_eq]⟩
    · have hsz_gt1 : 1 < subtreeCard hT₁ r₁ v₁ := by
        obtain ⟨u, hu⟩ := hint₁
        have := subtreeCard_pos hT₁ r₁ u
        have := subtreeCard_lt_of_isChild hT₁ r₁ hu
        omega
      have hint₂ : (hT₂.children r₂ v₂).Nonempty := by
        rcases Set.eq_empty_or_nonempty (hT₂.children r₂ v₂) with hempty | hne
        · have := (subtreeCard_eq_one_iff_children_empty hT₂ r₂ v₂).mpr hempty
          omega
        · exact hne
      rw [labelledTreePolyInt_internal hT₁ r₁ ℓ₁ hint₁,
        labelledTreePolyInt_internal hT₂ r₂ ℓ₂ hint₂, hdeg_eq, hlab_eq] at hpoly
      have hmul_eq :
          C (Nat.nth Nat.Prime (ℓ₂ v₂) : ℤ) * X *
            ∏ u ∈ childrenFinsetOf hT₁ r₁ v₁, labelledTreePolyInt hT₁ r₁ ℓ₁ u =
          C (Nat.nth Nat.Prime (ℓ₂ v₂) : ℤ) * X *
            ∏ u ∈ childrenFinsetOf hT₂ r₂ v₂, labelledTreePolyInt hT₂ r₂ ℓ₂ u := by
        have h1 : X ^ subtreeCard hT₂ r₂ v₂ +
            C (Nat.nth Nat.Prime (ℓ₂ v₂) : ℤ) * X *
              ∏ u ∈ childrenFinsetOf hT₁ r₁ v₁, labelledTreePolyInt hT₁ r₁ ℓ₁ u =
            X ^ subtreeCard hT₂ r₂ v₂ +
            C (Nat.nth Nat.Prime (ℓ₂ v₂) : ℤ) * X *
              ∏ u ∈ childrenFinsetOf hT₂ r₂ v₂, labelledTreePolyInt hT₂ r₂ ℓ₂ u :=
          add_right_cancel hpoly
        exact add_left_cancel h1
      have hcx_ne : (C (Nat.nth Nat.Prime (ℓ₂ v₂) : ℤ) * X : ℤ[X]) ≠ 0 := by
        refine mul_ne_zero (C_ne_zero.mpr ?_) X_ne_zero
        exact Nat.cast_ne_zero.mpr (Nat.prime_nth_prime (ℓ₂ v₂)).ne_zero
      have hprod_eq := mul_left_cancel₀ hcx_ne hmul_eq
      have hmset_eq := multiset_map_eq_of_prod_labelledTreePolyInt_eq
        hT₁ hT₂ r₁ r₂ ℓ₁ ℓ₂ _ _ hprod_eq
      obtain ⟨σfin, hσfin⟩ := exists_equiv_of_multiset_map_eq hmset_eq
      let σ : hT₁.children r₁ v₁ ≃ hT₂.children r₂ v₂ :=
        (Equiv.subtypeEquivRight fun _ => by
          rw [mem_childrenFinsetOf_iff, hT₁.mem_children_iff]).symm.trans
          (σfin.trans (Equiv.subtypeEquivRight fun _ => by
            rw [mem_childrenFinsetOf_iff, hT₂.mem_children_iff]))
      have hσ : ∀ c : hT₁.children r₁ v₁,
          labelledTreePolyInt hT₁ r₁ ℓ₁ c.1 = labelledTreePolyInt hT₂ r₂ ℓ₂ (σ c).1 :=
        fun c => hσfin ⟨c.1, (mem_childrenFinsetOf_iff hT₁ r₁ v₁ c.1).mpr c.2⟩
      have hsub : ∀ c : hT₁.children r₁ v₁,
          ∃ ec : hT₁.sector r₁ c.1 ≃ hT₂.sector r₂ (σ c).1,
            ec ⟨c.1, hT₁.isAncestor_refl r₁ c.1⟩ = ⟨(σ c).1, hT₂.isAncestor_refl r₂ (σ c).1⟩ ∧
            (∀ x y, T₂.Adj (ec x).1 (ec y).1 ↔ T₁.Adj x.1 y.1) ∧
            (∀ x, ℓ₂ (ec x).1 = ℓ₁ x.1) := fun c =>
        ih (subtreeCard hT₁ r₁ c.1) (hsz ▸ subtreeCard_lt_of_isChild hT₁ r₁ c.2)
          c.1 (σ c).1 rfl (hσ c)
      choose ec hec_root hec_adj hec_lab using hsub
      let split₁ : hT₁.sector r₁ v₁ ≃
          Option (Σ c : hT₁.children r₁ v₁, hT₁.sector r₁ c.1) :=
        { toFun := fun x =>
            if hx : x.1 = v₁ then none
            else some ((hT₁.sigmaChildrenSectorEquiv r₁ v₁).symm ⟨x.1, x.2, hx⟩)
          invFun := fun o =>
            match o with
            | none => ⟨v₁, hT₁.isAncestor_refl r₁ v₁⟩
            | some p =>
              ⟨(hT₁.sigmaChildrenSectorEquiv r₁ v₁ p).1,
                (hT₁.sigmaChildrenSectorEquiv r₁ v₁ p).2.1⟩
          left_inv := fun x => by
            by_cases hx : x.1 = v₁
            · ext; simp [hx]
            · ext; simp [hx]
          right_inv := fun o => by
            cases o with
            | none => simp
            | some p =>
              have hne : (hT₁.sigmaChildrenSectorEquiv r₁ v₁ p).1 ≠ v₁ :=
                (hT₁.sigmaChildrenSectorEquiv r₁ v₁ p).2.2
              simp only [hne, ↓reduceDIte]
              congr 1
              exact (hT₁.sigmaChildrenSectorEquiv r₁ v₁).symm_apply_apply p }
      let split₂ : hT₂.sector r₂ v₂ ≃
          Option (Σ c : hT₂.children r₂ v₂, hT₂.sector r₂ c.1) :=
        { toFun := fun y =>
            if hy : y.1 = v₂ then none
            else some ((hT₂.sigmaChildrenSectorEquiv r₂ v₂).symm ⟨y.1, y.2, hy⟩)
          invFun := fun o =>
            match o with
            | none => ⟨v₂, hT₂.isAncestor_refl r₂ v₂⟩
            | some p =>
              ⟨(hT₂.sigmaChildrenSectorEquiv r₂ v₂ p).1,
                (hT₂.sigmaChildrenSectorEquiv r₂ v₂ p).2.1⟩
          left_inv := fun y => by
            by_cases hy : y.1 = v₂
            · ext; simp [hy]
            · ext; simp [hy]
          right_inv := fun o => by
            cases o with
            | none => simp
            | some p =>
              have hne : (hT₂.sigmaChildrenSectorEquiv r₂ v₂ p).1 ≠ v₂ :=
                (hT₂.sigmaChildrenSectorEquiv r₂ v₂ p).2.2
              simp only [hne, ↓reduceDIte]
              congr 1
              exact (hT₂.sigmaChildrenSectorEquiv r₂ v₂).symm_apply_apply p }
      let sigEquiv : (Σ c : hT₁.children r₁ v₁, hT₁.sector r₁ c.1) ≃
          (Σ c : hT₂.children r₂ v₂, hT₂.sector r₂ c.1) :=
        Equiv.sigmaCongr σ ec
      let e : hT₁.sector r₁ v₁ ≃ hT₂.sector r₂ v₂ :=
        split₁.trans ((Equiv.optionCongr sigEquiv).trans split₂.symm)
      have he_root : e ⟨v₁, hT₁.isAncestor_refl r₁ v₁⟩ = ⟨v₂, hT₂.isAncestor_refl r₂ v₂⟩ := by
        simp [e, split₁, split₂]
      have he_child : ∀ (c : hT₁.children r₁ v₁) (u : hT₁.sector r₁ c.1),
          (e ⟨u.1, hT₁.isAncestor_trans c.2.isAncestor u.2⟩).1 = (ec c u).1 := by
        intro c u
        have hne : u.1 ≠ v₁ := by
          obtain ⟨u, hu⟩ := u
          intro h
          dsimp only at h
          subst h
          exact hT₁.notMem_sector_of_isChild c.2 hu
        have hsym : (hT₁.sigmaChildrenSectorEquiv r₁ v₁).symm
            ⟨u.1, hT₁.isAncestor_trans c.2.isAncestor u.2, hne⟩ = ⟨c, u⟩ := by
          apply (hT₁.sigmaChildrenSectorEquiv r₁ v₁).injective
          rw [Equiv.apply_symm_apply]
          ext
          exact (hT₁.sigmaChildrenSectorEquiv_apply_val r₁ v₁ ⟨c, u⟩).symm
        dsimp only [e, Equiv.trans_apply, split₁, split₂, sigEquiv, Equiv.optionCongr,
          Equiv.sigmaCongr, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
        simp only [hne, ↓reduceDIte, hsym]
        exact hT₂.sigmaChildrenSectorEquiv_apply_val r₂ v₂ ⟨σ c, ec c u⟩
      have hval_split₁ : ∀ x : hT₁.sector r₁ v₁,
          x.1 = v₁ ∨ ∃ (c : hT₁.children r₁ v₁) (u : hT₁.sector r₁ c.1), u.1 = x.1 := by
        intro x
        by_cases hx : x.1 = v₁
        · exact Or.inl hx
        · right
          let p := (hT₁.sigmaChildrenSectorEquiv r₁ v₁).symm ⟨x.1, x.2, hx⟩
          exact ⟨p.1, p.2, hT₁.sigmaChildrenSectorEquiv_symm_snd_val r₁ v₁ ⟨x.1, x.2, hx⟩⟩
      refine ⟨e, he_root, fun x y => ?_, fun x => ?_⟩
      · rcases hval_split₁ x with hxv | ⟨c₁, u₁, hu₁⟩ <;>
        rcases hval_split₁ y with hyv | ⟨c₂, u₂, hu₂⟩
        · have hx' : x = ⟨v₁, hT₁.isAncestor_refl r₁ v₁⟩ := Subtype.ext hxv
          have hy' : y = ⟨v₁, hT₁.isAncestor_refl r₁ v₁⟩ := Subtype.ext hyv
          rw [hx', hy', he_root]
          simp
        · have hx' : x = ⟨v₁, hT₁.isAncestor_refl r₁ v₁⟩ := Subtype.ext hxv
          have hy' : y = ⟨u₂.1, hT₁.isAncestor_trans c₂.2.isAncestor u₂.2⟩ :=
            Subtype.ext hu₂.symm
          rw [hx', hy', he_root, he_child c₂ u₂]
          rw [(adj_in_sector_iff hT₂ r₂ v₂ (hT₂.isAncestor_refl r₂ v₂)
            (hT₂.isAncestor_trans (σ c₂).2.isAncestor (ec c₂ u₂).2)).1 rfl]
          rw [(adj_in_sector_iff hT₁ r₁ v₁ (hT₁.isAncestor_refl r₁ v₁)
            (hT₁.isAncestor_trans c₂.2.isAncestor u₂.2)).1 rfl]
          constructor
          · intro hch2
            have heq2 : (ec c₂ u₂).1 = (σ c₂).1 := by
              have hc := hT₂.mem_children_iff.mp hch2
              by_contra hne'
              have hlt := (hT₂.isChild_iff_adj_and_dist_eq).mp hc
              have hltc := (hT₂.isChild_iff_adj_and_dist_eq).mp (σ c₂).2
              have hdist := (hT₂.isAncestor_iff_dist_add_dist_eq).mp (ec c₂ u₂).2
              have hdpos : 0 < T₂.dist (σ c₂).1 (ec c₂ u₂).1 :=
                Nat.pos_of_ne_zero fun h0 => hne' (hT₂.connected.dist_eq_zero_iff.mp h0).symm
              omega
            have hu_eq : u₂ = ⟨c₂.1, hT₁.isAncestor_refl r₁ c₂.1⟩ := by
              apply (ec c₂).injective
              rw [hec_root c₂]
              exact Subtype.ext heq2
            rw [hu_eq]
            exact c₂.2
          · intro hch1
            have hu_eq : u₂ = ⟨c₂.1, hT₁.isAncestor_refl r₁ c₂.1⟩ := by
              ext
              have hc := hT₁.mem_children_iff.mp hch1
              by_contra hne'
              have hlt := (hT₁.isChild_iff_adj_and_dist_eq).mp hc
              have hltc := (hT₁.isChild_iff_adj_and_dist_eq).mp c₂.2
              have hdist := (hT₁.isAncestor_iff_dist_add_dist_eq).mp u₂.2
              have hdpos : 0 < T₁.dist c₂.1 u₂.1 :=
                Nat.pos_of_ne_zero fun h0 => hne' (hT₁.connected.dist_eq_zero_iff.mp h0).symm
              omega
            rw [hu_eq, hec_root c₂]
            exact (σ c₂).2
        · have hx' : x = ⟨u₁.1, hT₁.isAncestor_trans c₁.2.isAncestor u₁.2⟩ :=
            Subtype.ext hu₁.symm
          have hy' : y = ⟨v₁, hT₁.isAncestor_refl r₁ v₁⟩ := Subtype.ext hyv
          rw [hx', hy', he_root, he_child c₁ u₁, adj_comm, T₁.adj_comm]
          rw [(adj_in_sector_iff hT₂ r₂ v₂ (hT₂.isAncestor_refl r₂ v₂)
            (hT₂.isAncestor_trans (σ c₁).2.isAncestor (ec c₁ u₁).2)).1 rfl]
          rw [(adj_in_sector_iff hT₁ r₁ v₁ (hT₁.isAncestor_refl r₁ v₁)
            (hT₁.isAncestor_trans c₁.2.isAncestor u₁.2)).1 rfl]
          constructor
          · intro hch2
            have heq2 : (ec c₁ u₁).1 = (σ c₁).1 := by
              have hc := hT₂.mem_children_iff.mp hch2
              by_contra hne'
              have hlt := (hT₂.isChild_iff_adj_and_dist_eq).mp hc
              have hltc := (hT₂.isChild_iff_adj_and_dist_eq).mp (σ c₁).2
              have hdist := (hT₂.isAncestor_iff_dist_add_dist_eq).mp (ec c₁ u₁).2
              have hdpos : 0 < T₂.dist (σ c₁).1 (ec c₁ u₁).1 :=
                Nat.pos_of_ne_zero fun h0 => hne' (hT₂.connected.dist_eq_zero_iff.mp h0).symm
              omega
            have hu_eq : u₁ = ⟨c₁.1, hT₁.isAncestor_refl r₁ c₁.1⟩ := by
              apply (ec c₁).injective
              rw [hec_root c₁]
              exact Subtype.ext heq2
            rw [hu_eq]
            exact c₁.2
          · intro hch1
            have hu_eq : u₁ = ⟨c₁.1, hT₁.isAncestor_refl r₁ c₁.1⟩ := by
              ext
              have hc := hT₁.mem_children_iff.mp hch1
              by_contra hne'
              have hlt := (hT₁.isChild_iff_adj_and_dist_eq).mp hc
              have hltc := (hT₁.isChild_iff_adj_and_dist_eq).mp c₁.2
              have hdist := (hT₁.isAncestor_iff_dist_add_dist_eq).mp u₁.2
              have hdpos : 0 < T₁.dist c₁.1 u₁.1 :=
                Nat.pos_of_ne_zero fun h0 => hne' (hT₁.connected.dist_eq_zero_iff.mp h0).symm
              omega
            rw [hu_eq, hec_root c₁]
            exact (σ c₁).2
        · have hx' : x = ⟨u₁.1, hT₁.isAncestor_trans c₁.2.isAncestor u₁.2⟩ :=
            Subtype.ext hu₁.symm
          have hy' : y = ⟨u₂.1, hT₁.isAncestor_trans c₂.2.isAncestor u₂.2⟩ :=
            Subtype.ext hu₂.symm
          rw [hx', hy', he_child c₁ u₁, he_child c₂ u₂]
          by_cases hc : c₁ = c₂
          · subst hc
            exact hec_adj c₁ u₁ u₂
          · constructor
            · intro hadj2
              have hceq := (adj_in_sector_iff hT₂ r₂ v₂
                (hT₂.isAncestor_trans (σ c₁).2.isAncestor (ec c₁ u₁).2)
                (hT₂.isAncestor_trans (σ c₂).2.isAncestor (ec c₂ u₂).2)).2
                (σ c₁).1 (σ c₂).1 (σ c₁).2 (σ c₂).2 (ec c₁ u₁).2 (ec c₂ u₂).2 hadj2
              exact absurd (σ.injective (Subtype.ext hceq)) hc
            · intro hadj1
              have hceq := (adj_in_sector_iff hT₁ r₁ v₁
                (hT₁.isAncestor_trans c₁.2.isAncestor u₁.2)
                (hT₁.isAncestor_trans c₂.2.isAncestor u₂.2)).2
                c₁.1 c₂.1 c₁.2 c₂.2 u₁.2 u₂.2 hadj1
              exact absurd (Subtype.ext hceq) hc
      · rcases hval_split₁ x with hxv | ⟨c, u, hu⟩
        · have hx' : x = ⟨v₁, hT₁.isAncestor_refl r₁ v₁⟩ := Subtype.ext hxv
          rw [hx', he_root, hlab_eq]
        · have hx' : x = ⟨u.1, hT₁.isAncestor_trans c.2.isAncestor u.2⟩ := Subtype.ext hu.symm
          rw [hx', he_child c u, hec_lab c u]

/-- **Lemma 5 (integer form, `main.tex:434-452`)**: `labelledTreePolyInt` at the root is a complete
invariant for finite rooted labelled trees. -/
theorem labelledTreePolyInt_eq_iff_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r₁ : V₁) (r₂ : V₂)
    (ℓ₁ : V₁ → ℕ) (ℓ₂ : V₂ → ℕ) :
    labelledTreePolyInt hT₁ r₁ ℓ₁ r₁ = labelledTreePolyInt hT₂ r₂ ℓ₂ r₂ ↔
      ∃ φ : T₁ ≃g T₂, φ r₁ = r₂ ∧ ∀ v, ℓ₂ (φ v) = ℓ₁ v := by
  constructor
  · intro hpoly
    obtain ⟨e, he_root, he_adj, he_lab⟩ :=
      exists_sector_iso_of_labelledTreePolyInt_eq hT₁ hT₂ r₁ r₂ ℓ₁ ℓ₂
        (subtreeCard hT₁ r₁ r₁) r₁ r₂ rfl hpoly
    let u₁ : V₁ ≃ hT₁.sector r₁ r₁ :=
      ⟨fun v => ⟨v, hT₁.isAncestor_root r₁ v⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
    let u₂ : hT₂.sector r₂ r₂ ≃ V₂ :=
      ⟨Subtype.val, fun v => ⟨v, hT₂.isAncestor_root r₂ v⟩, fun _ => rfl, fun _ => rfl⟩
    refine ⟨⟨u₁.trans (e.trans u₂), fun {a b} => he_adj (u₁ a) (u₁ b)⟩, ?_, fun v => he_lab (u₁ v)⟩
    change (e ⟨r₁, hT₁.isAncestor_refl r₁ r₁⟩).1 = r₂
    rw [he_root]
  · rintro ⟨φ, hroot, hlab⟩
    exact (labelledTreePolyInt_map_iso hT₁ hT₂ φ hroot hlab r₁).symm.trans (by rw [hroot])

/-- **Lemma 5 (`main.tex:434-452`)**: the rational polynomial `C_r(x)` is a complete invariant
for finite rooted labelled trees. -/
theorem labelledTreePoly_eq_iff_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r₁ : V₁) (r₂ : V₂)
    (ℓ₁ : V₁ → ℕ) (ℓ₂ : V₂ → ℕ) :
    labelledTreePoly hT₁ r₁ ℓ₁ r₁ = labelledTreePoly hT₂ r₂ ℓ₂ r₂ ↔
      ∃ φ : T₁ ≃g T₂, φ r₁ = r₂ ∧ ∀ v, ℓ₂ (φ v) = ℓ₁ v := by
  rw [← labelledTreePolyInt_eq_iff_iso hT₁ hT₂ r₁ r₂ ℓ₁ ℓ₂, labelledTreePoly, labelledTreePoly]
  exact (Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int).eq_iff

/-- **Lemma 3 (`lem:MRDerand`, `main.tex:338-359`)**: the univariate polynomial `C_T(x)` is a
complete invariant for finite rooted unlabelled trees. -/
theorem treePoly_eq_iff_iso {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (r₁ : V₁) (r₂ : V₂) :
    treePoly hT₁ r₁ r₁ = treePoly hT₂ r₂ r₂ ↔
      ∃ φ : T₁ ≃g T₂, φ r₁ = r₂ := by
  rw [treePoly, treePoly, labelledTreePoly_eq_iff_iso hT₁ hT₂ r₁ r₂]
  simp

/-! ### Explicit Evaluation Bounds, Chebyshev Prime Bounds, and CRT Completeness -/

/-- Nonnegativity and explicit upper bound on `C_v(a)` at nonnegative integer evaluation points
`a ≥ 0` when all prime labels satisfy `p_{ℓ(u)} ≤ B`. -/
theorem eval_labelledTreePolyInt_bounds {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) (ℓ : V → ℕ) {B : ℕ}
    (hB : ∀ u, Nat.nth Nat.Prime (ℓ u) ≤ B) {a : ℤ} (ha : 0 ≤ a) (v : V) :
    0 ≤ (labelledTreePolyInt hT r ℓ v).eval a ∧
      (labelledTreePolyInt hT r ℓ v).eval a ≤
        ((a + 1) * ((B : ℤ) + 2)) ^ subtreeCard hT r v := by
  classical
  set M : ℤ := (a + 1) * ((B : ℤ) + 2)
  have hM1 : 1 ≤ M := by
    have : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
    nlinarith
  have ha_le_M : a ≤ M := by
    have : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
    nlinarith
  induction hsz : subtreeCard hT r v using Nat.strong_induction_on generalizing v with
  | ind m ih =>
    have hp_le : (Nat.nth Nat.Prime (ℓ v) : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB v
    have hp_nn : (0 : ℤ) ≤ (Nat.nth Nat.Prime (ℓ v) : ℤ) := Nat.cast_nonneg _
    rcases Set.eq_empty_or_nonempty (hT.children r v) with hleaf | hint
    · have hm1 : m = 1 :=
        hsz.symm.trans ((subtreeCard_eq_one_iff_children_empty hT r v).mpr hleaf)
      rw [labelledTreePolyInt_leaf hT r ℓ hleaf, hm1, pow_one]
      simp only [eval_add, eval_X, eval_C]
      refine ⟨by linarith, by nlinarith⟩
    · rw [labelledTreePolyInt_internal hT r ℓ hint]
      simp only [eval_add, eval_pow, eval_mul, eval_X, eval_C, eval_prod]
      have hchild : ∀ u ∈ childrenFinsetOf hT r v,
          0 ≤ (labelledTreePolyInt hT r ℓ u).eval a ∧
            (labelledTreePolyInt hT r ℓ u).eval a ≤ M ^ subtreeCard hT r u := by
        intro u hu
        have hlt : subtreeCard hT r u < m :=
          hsz ▸ subtreeCard_lt_of_isChild hT r ((mem_childrenFinsetOf_iff hT r v u).mp hu)
        exact ih (subtreeCard hT r u) hlt u rfl
      have hprod_nn : 0 ≤ ∏ u ∈ childrenFinsetOf hT r v, (labelledTreePolyInt hT r ℓ u).eval a :=
        Finset.prod_nonneg fun u hu => (hchild u hu).1
      have hprod_le :
          ∏ u ∈ childrenFinsetOf hT r v, (labelledTreePolyInt hT r ℓ u).eval a ≤
            M ^ (∑ u ∈ childrenFinsetOf hT r v, subtreeCard hT r u) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        have hgen : ∀ s : Finset V,
            (∀ u ∈ s, 0 ≤ (labelledTreePolyInt hT r ℓ u).eval a ∧
              (labelledTreePolyInt hT r ℓ u).eval a ≤ M ^ subtreeCard hT r u) →
            ∏ u ∈ s, (labelledTreePolyInt hT r ℓ u).eval a ≤
              ∏ u ∈ s, M ^ subtreeCard hT r u := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hx ihs =>
            rw [Finset.prod_insert hx, Finset.prod_insert hx]
            exact mul_le_mul (hs x (Finset.mem_insert_self x s)).2
              (ihs fun u hu => hs u (Finset.mem_insert_of_mem hu))
              (Finset.prod_nonneg fun u hu => (hs u (Finset.mem_insert_of_mem hu)).1)
              (by positivity)
        exact hgen _ hchild
      have hnv : subtreeCard hT r v =
          1 + ∑ u ∈ childrenFinsetOf hT r v, subtreeCard hT r u :=
        subtreeCard_eq_one_add_sum_children hT r v
      set s : ℕ := ∑ u ∈ childrenFinsetOf hT r v, subtreeCard hT r u
      have hpow_ge1 : (1 : ℤ) ≤ M ^ s := one_le_pow₀ hM1
      have ha_pow : a ^ (1 + s) ≤ a * M ^ s := by
        rw [Nat.add_comm 1 s, pow_succ']
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha ha_le_M s) ha
      refine ⟨by positivity, ?_⟩
      rw [← hsz, hnv]
      calc a ^ (1 + s) + (Nat.nth Nat.Prime (ℓ v) : ℤ) * a *
              (∏ u ∈ childrenFinsetOf hT r v, (labelledTreePolyInt hT r ℓ u).eval a) +
              (Nat.nth Nat.Prime (ℓ v) : ℤ)
          ≤ a * M ^ s + (B : ℤ) * a * M ^ s + (B : ℤ) * M ^ s := by
            have h1 : (Nat.nth Nat.Prime (ℓ v) : ℤ) * a *
                (∏ u ∈ childrenFinsetOf hT r v, (labelledTreePolyInt hT r ℓ u).eval a) ≤
                (B : ℤ) * a * M ^ s := by
              have hpa : (Nat.nth Nat.Prime (ℓ v) : ℤ) * a ≤ (B : ℤ) * a :=
                mul_le_mul_of_nonneg_right hp_le ha
              exact (mul_le_mul_of_nonneg_left hprod_le (mul_nonneg hp_nn ha)).trans
                (mul_le_mul_of_nonneg_right hpa (by positivity))
            have h2 : (Nat.nth Nat.Prime (ℓ v) : ℤ) ≤ (B : ℤ) * M ^ s :=
              hp_le.trans (le_mul_of_one_le_right (Nat.cast_nonneg B) hpow_ge1)
            linarith
        _ = (a + (B : ℤ) * a + (B : ℤ)) * M ^ s := by ring
        _ ≤ M * M ^ s := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [M]
            nlinarith
        _ = M ^ (1 + s) := by rw [Nat.add_comm 1 s, pow_succ']

/-- Explicit polynomial upper bound on the `k`-th prime number via Chebyshev's lower bound
`Chebyshev.pi_ge_of_four_le`. -/
theorem nth_prime_le_poly (k : ℕ) : Nat.nth Nat.Prime k ≤ 16 * (k + 2) ^ 2 := by
  set N : ℕ := 16 * (k + 2) ^ 2
  have hN4 : 4 ≤ N := by
    have hk2 : 4 ≤ (k + 2) ^ 2 := by
      have : 2 ≤ k + 2 := by omega
      nlinarith
    dsimp only [N]
    omega
  have hpi := Chebyshev.pi_ge_of_four_le hN4
  have hs_pos : (0 : ℝ) < (4 * (k + 2) : ℝ) := by positivity
  have hN_eq : (N : ℝ) = (4 * (k + 2) : ℝ) ^ 2 := by
    push_cast [N]
    ring
  have hlogN : Real.log (N : ℝ) ≤ 2 * (4 * (k + 2) : ℝ) := by
    rw [hN_eq, Real.log_pow]
    push_cast
    have h1 := Real.log_le_sub_one_of_pos hs_pos
    linarith
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hpi_gt : (k : ℝ) + 1 < (Nat.primeCounting N : ℝ) := by
    have h1 : (N : ℝ) * (1 / 2) / (2 * (4 * (k + 2) : ℝ)) < (N : ℝ) * Real.log 2 / Real.log N := by
      have hnum : (N : ℝ) * (1 / 2) < (N : ℝ) * Real.log 2 :=
        mul_lt_mul_of_pos_left hlog2 (by positivity)
      exact (div_lt_div_of_pos_right hnum (by positivity)).trans_le
        (div_le_div_of_nonneg_left (by positivity) hlog_pos hlogN)
    have h2 : (N : ℝ) * (1 / 2) / (2 * (4 * (k + 2) : ℝ)) = (k : ℝ) + 2 := by
      rw [hN_eq]
      field_simp
      ring
    linarith
  have hk_lt : k < Nat.primeCounting N := by
    exact_mod_cast (show (k : ℝ) < (Nat.primeCounting N : ℝ) by linarith)
  have hle : Nat.nth Nat.Prime k < N + 1 := by
    rw [Nat.primeCounting, Nat.primeCounting'] at hk_lt
    exact Nat.nth_lt_of_lt_count hk_lt
  omega

/-- Explicit Chebyshev lower bound on the primorial: `2 ^ m < primorial (4 * m + 160000)`. -/
theorem two_pow_lt_primorial (m : ℕ) : 2 ^ m < primorial (4 * m + 160000) := by
  set N : ℕ := 4 * m + 160000
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have htheta := Chebyshev.theta_ge N
  rw [Chebyshev.theta_eq_log_primorial (N : ℝ), Nat.floor_natCast] at htheta
  set t : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
  have ht2 : t ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : t ^ 4 = (N : ℝ) := by
    have : t ^ 4 = (t ^ 2) ^ 2 := by ring
    rw [this, ht2, Real.sq_sqrt hN_pos.le]
  have ht20 : (20 : ℝ) ≤ t := by
    have hN16 : (20 : ℝ) ^ 4 ≤ (N : ℝ) := by
      have : 160000 ≤ N := by omega
      exact_mod_cast this
    have hs400 : (400 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hN_pos.le]
      linarith [hN16]
    rw [show t = Real.sqrt (Real.sqrt (N : ℝ)) from rfl,
      Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
    linarith
  have hlogN : Real.log (N : ℝ) ≤ 4 * t := by
    rw [← ht4, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos ht_pos]
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ 1 + 4 * t := by
    have hle2N : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      linarith
    have h1 := Real.log_le_log (by positivity) hle2N
    rw [Real.log_mul (by norm_num) hN_pos.ne'] at h1
    linarith [Real.log_two_lt_d9]
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_two_lt_d9]
  have hbound : (m : ℝ) * Real.log 2 < Real.log (primorial N : ℝ) := by
    have h1 : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ 8 * t ^ 3 := by
      rw [← ht2]
      have h2t2 : 0 ≤ 2 * t ^ 2 := by positivity
      nlinarith
    have h2 : (N : ℝ) / 4 < (N : ℝ) * (69 / 100) - (1 + 4 * t) - 8 * t ^ 3 := by
      rw [← ht4]
      have ht3_pos : (0 : ℝ) < t ^ 3 := by positivity
      nlinarith
    have hmN : (m : ℝ) * Real.log 2 < (N : ℝ) / 4 := by
      have hN4 : (4 * m : ℝ) < (N : ℝ) := by
        exact_mod_cast (show 4 * m < N by omega)
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    have hNlog2 : (N : ℝ) * (69 / 100) < (N : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left hlog2_gt hN_pos
    linarith
  have hexp : ((2 ^ m : ℕ) : ℝ) < (primorial N : ℝ) := by
    rw [← Real.log_lt_log_iff (by positivity) (by exact_mod_cast primorial_pos N), Nat.cast_pow,
      Real.log_pow]
    norm_cast at hbound ⊢
  exact_mod_cast hexp

/-- If two nonnegative integers `a, b < primorial P` are congruent modulo every prime `p ≤ P`,
then `a = b`. -/
theorem eq_of_mod_primes_eq {a b P : ℕ} (ha : a < primorial P) (hb : b < primorial P)
    (hmod : ∀ p ≤ P, p.Prime → a % p = b % p) : a = b := by
  have hdvd : (primorial P : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
    rw [primorial_eq_prod_primesLE, Nat.cast_prod]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro p hp q hq hpq
      have hpp := Nat.prime_of_mem_primesLE hp
      have hqp := Nat.prime_of_mem_primesLE hq
      have hcop : Nat.Coprime p q :=
        hpp.coprime_iff_not_dvd.mpr fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hd)
      exact Nat.isCoprime_iff_coprime.mpr hcop
    · intro p hp
      have hpp := Nat.prime_of_mem_primesLE hp
      have hple := Nat.le_of_mem_primesLE hp
      have hm : a ≡ b [MOD p] := hmod p hple hpp
      exact Int.ModEq.dvd (Int.natCast_modEq_iff.mpr hm).symm
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg : (primorial P : ℤ) ∣ ((b : ℤ) - (a : ℤ)) := by
      have := dvd_neg.mpr hdvd
      rwa [neg_sub] at this
    have hle := Int.le_of_dvd (by omega) hneg
    omega
  · have hle := Int.le_of_dvd (by omega) hdvd
    omega

/-- **Chinese Remainder & Interpolation Completeness (`main.tex:219-220`, `main.tex:459-463`)**:
two integer polynomials of degree at most `n` whose evaluations at `0, …, n` lie in
`[0, primorial P)` are equal iff their residues `(f.eval a) % p` agree for all `a ≤ n` and all
primes `p ≤ P`. -/
theorem poly_eq_of_eval_mod_primes_eq {f g : ℤ[X]} {n P : ℕ}
    (hf_deg : f.natDegree ≤ n) (hg_deg : g.natDegree ≤ n)
    (hf_bd : ∀ a ≤ n, 0 ≤ f.eval (a : ℤ) ∧ f.eval (a : ℤ) < (primorial P : ℤ))
    (hg_bd : ∀ a ≤ n, 0 ≤ g.eval (a : ℤ) ∧ g.eval (a : ℤ) < (primorial P : ℤ))
    (hmod : ∀ a ≤ n, ∀ p ≤ P, p.Prime →
      (f.eval (a : ℤ)).toNat % p = (g.eval (a : ℤ)).toNat % p) :
    f = g := by
  have heval : ∀ a ≤ n, f.eval (a : ℤ) = g.eval (a : ℤ) := by
    intro a ha
    have hfa := hf_bd a ha
    have hga := hg_bd a ha
    have hnat : (f.eval (a : ℤ)).toNat = (g.eval (a : ℤ)).toNat :=
      eq_of_mod_primes_eq (by omega) (by omega) (hmod a ha)
    omega
  by_contra hne
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (f - g).natDegree ≤ n := (natDegree_sub_le f g).trans (max_le hf_deg hg_deg)
  let pts : Finset ℤ := (Finset.range (n + 1)).image (fun a : ℕ => (a : ℤ))
  have hpts_card : pts.card = n + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hsub_roots : pts.val ⊆ (f - g).roots := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hz)
    rw [mem_roots hsub_ne, IsRoot.def, eval_sub,
      heval a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)), sub_self]
  have hcard_le : pts.card ≤ (f - g).roots.card := by
    have hnd : pts.val.Nodup := pts.nodup
    exact Multiset.card_le_card ((Multiset.le_iff_subset hnd).mpr hsub_roots)
  have hroots_le : (f - g).roots.card ≤ (f - g).natDegree := card_roots' (f - g)
  omega

end Papers.arxiv_2408_10338
