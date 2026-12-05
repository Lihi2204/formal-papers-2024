module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15160.PolynomialSubspaces
public import PaperLib.FieldTheory.Finite.PolynomialCoprimality
public import PaperLib.InformationTheory.Coding.TwistedReedSolomonExt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Abel

/-!
# Polynomial GCD Counting and Triple Recovery Probabilities

This module formalizes the Section 6 polynomial counting arguments and Section 5 recovery
probability guarantees of Couvreur–Pratihar–Tanısalı–Zappatore (`arXiv:2412.15160v2`), under
standard Lean axioms:

1. **GCD condition and triple/pair finsets (`SatisfiesGcdCond`, `highDimTripleSet`,
   `badTripleSet`, `badTripleFixTwoSet`, `goodPairSet`, `goodPairSubspaceSet`)**: finite sets
   $\Psi, \Gamma, \Gamma_0, \mathcal{G}, \mathcal{G}_E$ for a codimension-1 subspace
   $E \le \mathbb{F}_q[x]_{<k}$ and $R = E \oplus \langle c \rangle$, together with exact
   cardinality, partition, and specialization links (`lem_counting`, `lem_small_gcd_prob`) to
   `PaperLib.FieldTheory.Finite.PolynomialCoprimality`.
2. **Pivot reduction (`remark_reduction`, `card_badTripleSet_le`,
   `card_badTripleSet_fix_two_le`)**:
   high-dimension consequence of `SatisfiesGcdCond` when $f_1 \in R \setminus E$ and
   $f_2, f_3 \in E$, and the 3-stratum pivot linear-automorphism injection bounding $|\Gamma|$ and
   $|\Gamma_0|$ in terms of $|(E \times E) \setminus \mathcal{G}_E|$.
3. **Unconditional density and main probability theorems (`lem_main_gcd_density`,
   `lem_subspace_density_transfer`, `thm_main_triple_prob`, `cor_append_poly_prob`,
   `rem_recoveringE_union_bound`, `thm_main_star`)**: a telescoping complement bound proving
   $|\mathcal{G}| / q^{2k} \ge 1 - q^{-7}$ unconditionally for all $q \ge 2$ and $k, t \ge 17$,
   codimension-1 density transfer to $\mathcal{G}_E$, conditional triple acceptance probability
   $\ge 1 - q^{-2}$, append-round probability, and the $(k - 3)$-round independent-trial union
   bound, accompanied by concrete joint witnesses over `ZMod 2` and `ZMod 5`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open Polynomial

/-! ### Section 6 definitions: GCD condition and polynomial triple/pair finsets -/

section Definitions

/-- **GCD condition**: a pair `(f, g)` of polynomials in
`Polynomial.degreeLT F k` satisfies the GCD condition for parameters `(k, t)` if
`deg(gcd(f, g)) + (if k < t then 5 else k - t + 5) < max (deg f) (deg g)`. -/
def SatisfiesGcdCond {F : Type*} [Field F] [DecidableEq F] (k t : ℕ) (f g : F[X]) : Prop :=
  f ∈ Polynomial.degreeLT F k ∧ g ∈ Polynomial.degreeLT F k ∧
    (EuclideanDomain.gcd f g).natDegree + (if k < t then 5 else k - t + 5) <
      max f.natDegree g.natDegree

/-- Defining characterization of `SatisfiesGcdCond`. -/
theorem satisfiesGcdCond_def {F : Type*} [Field F] [DecidableEq F] (k t : ℕ) (f g : F[X]) :
    SatisfiesGcdCond k t f g =
      (f ∈ Polynomial.degreeLT F k ∧ g ∈ Polynomial.degreeLT F k ∧
        (EuclideanDomain.gcd f g).natDegree + (if k < t then 5 else k - t + 5) <
          max f.natDegree g.natDegree) := (rfl)

/-- Unfolding equivalence for `SatisfiesGcdCond`. -/
theorem satisfiesGcdCond_iff {F : Type*} [Field F] [DecidableEq F] {k t : ℕ} {f g : F[X]} :
    SatisfiesGcdCond k t f g ↔
      f ∈ Polynomial.degreeLT F k ∧ g ∈ Polynomial.degreeLT F k ∧
        (EuclideanDomain.gcd f g).natDegree + (if k < t then 5 else k - t + 5) <
          max f.natDegree g.natDegree := Iff.rfl

private lemma natDegree_gcd_comm' {F : Type*} [Field F] [DecidableEq F] (f g : F[X]) :
    (EuclideanDomain.gcd f g).natDegree = (EuclideanDomain.gcd g f).natDegree := by
  have hd12 : EuclideanDomain.gcd f g ∣ EuclideanDomain.gcd g f :=
    EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right f g) (EuclideanDomain.gcd_dvd_left f g)
  have hd21 : EuclideanDomain.gcd g f ∣ EuclideanDomain.gcd f g :=
    EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right g f) (EuclideanDomain.gcd_dvd_left g f)
  by_cases h1 : EuclideanDomain.gcd f g = 0
  · rw [h1] at hd12
    rw [h1, zero_dvd_iff.mp hd12]
  · have h2 : EuclideanDomain.gcd g f ≠ 0 := fun h0 ↦ h1 (zero_dvd_iff.mp (h0 ▸ hd21))
    exact le_antisymm (Polynomial.natDegree_le_of_dvd hd12 h2)
      (Polynomial.natDegree_le_of_dvd hd21 h1)

/-- `SatisfiesGcdCond` is symmetric in `f` and `g`. -/
theorem satisfiesGcdCond_comm {F : Type*} [Field F] [DecidableEq F] {k t : ℕ} {f g : F[X]} :
    SatisfiesGcdCond k t f g ↔ SatisfiesGcdCond k t g f := by
  simp only [satisfiesGcdCond_iff, natDegree_gcd_comm', max_comm]; tauto

private lemma natDegree_gcd_zero_left {F : Type*} [Field F] [DecidableEq F] {g : F[X]}
    (hg : g ≠ 0) : (EuclideanDomain.gcd 0 g).natDegree = g.natDegree := by
  have h1 : EuclideanDomain.gcd 0 g ∣ g := EuclideanDomain.gcd_dvd_right 0 g
  have h2 : g ∣ EuclideanDomain.gcd 0 g := EuclideanDomain.dvd_gcd (dvd_zero g) dvd_rfl
  have hne : EuclideanDomain.gcd 0 g ≠ 0 := fun h0 ↦ hg (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  exact le_antisymm (Polynomial.natDegree_le_of_dvd h1 hg) (Polynomial.natDegree_le_of_dvd h2 hne)

/-- Any pair `(f, g)` satisfying `SatisfiesGcdCond` has both `f ≠ 0` and `g ≠ 0`. -/
theorem ne_zero_of_satisfiesGcdCond {F : Type*} [Field F] [DecidableEq F] {k t : ℕ}
    {f g : F[X]} (h : SatisfiesGcdCond k t f g) : f ≠ 0 ∧ g ≠ 0 := by
  rcases h with ⟨_, _, hlt⟩
  have hm : 5 ≤ (if k < t then 5 else k - t + 5) := by split_ifs <;> omega
  constructor
  · rintro rfl
    by_cases hg0 : g = 0
    · subst hg0; simp only [Polynomial.natDegree_zero, max_self] at hlt; omega
    · rw [natDegree_gcd_zero_left hg0, Polynomial.natDegree_zero, Nat.zero_max] at hlt; omega
  · rintro rfl
    by_cases hf0 : f = 0
    · subst hf0; simp only [Polynomial.natDegree_zero, max_self] at hlt; omega
    · rw [natDegree_gcd_comm', natDegree_gcd_zero_left hf0, Polynomial.natDegree_zero,
        Nat.max_zero] at hlt; omega

/-- Zero never satisfies `SatisfiesGcdCond` on the left. -/
@[simp]
theorem satisfiesGcdCond_zero_left {F : Type*} [Field F] [DecidableEq F]
    (k t : ℕ) (g : F[X]) : ¬ SatisfiesGcdCond k t 0 g := fun h ↦
  (ne_zero_of_satisfiesGcdCond h).1 rfl

/-- Zero never satisfies `SatisfiesGcdCond` on the right. -/
@[simp]
theorem satisfiesGcdCond_zero_right {F : Type*} [Field F] [DecidableEq F]
    (k t : ℕ) (f : F[X]) : ¬ SatisfiesGcdCond k t f 0 := fun h ↦
  (ne_zero_of_satisfiesGcdCond h).2 rfl

/-- Finite set of all polynomials in `Polynomial.degreeLT F k` over a finite field `F`. -/
def degreeLTFinset (F : Type*) [Field F] [Fintype F] (k : ℕ) : Finset F[X] :=
  Finset.univ.map
    ((Polynomial.degreeLTEquiv F k).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)

/-- Unfolding formula for `degreeLTFinset`. -/
theorem degreeLTFinset_def (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    degreeLTFinset F k = Finset.univ.map
      ((Polynomial.degreeLTEquiv F k).symm.toEmbedding.trans
        ⟨Subtype.val, Subtype.val_injective⟩) := (rfl)

/-- Membership in `degreeLTFinset F k` coincides with membership in `Polynomial.degreeLT F k`. -/
@[simp]
theorem mem_degreeLTFinset {F : Type*} [Field F] [Fintype F] {k : ℕ} {f : F[X]} :
    f ∈ degreeLTFinset F k ↔ f ∈ Polynomial.degreeLT F k := by
  rw [degreeLTFinset_def, Finset.mem_map]
  simp only [Finset.mem_univ, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Function.Embedding.coeFn_mk, true_and]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ ((Polynomial.degreeLTEquiv F k).symm v).2,
    fun hf ↦ ⟨Polynomial.degreeLTEquiv F k ⟨f, hf⟩, by simp⟩⟩

/-- Over a finite field `F`, `degreeLTFinset F k` has cardinality `(Fintype.card F) ^ k`. -/
@[simp]
theorem card_degreeLTFinset (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    (degreeLTFinset F k).card = Fintype.card F ^ k := by
  rw [degreeLTFinset_def, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- Finite set of polynomials in `E ⊓ Polynomial.degreeLT F k` over a finite field `F`. -/
def subspaceFinset (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X]) :
    Finset F[X] :=
  @Finset.filter _ (· ∈ E) (Classical.decPred _) (degreeLTFinset F k)

/-- Unfolding formula for `subspaceFinset`. -/
theorem subspaceFinset_def (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X]) :
    subspaceFinset F k E =
      @Finset.filter _ (· ∈ E) (Classical.decPred _) (degreeLTFinset F k) := (rfl)

/-- `subspaceFinset F k E` is contained in `degreeLTFinset F k`. -/
theorem subspaceFinset_subset_degreeLTFinset (F : Type*) [Field F] [Fintype F]
    (k : ℕ) (E : Submodule F F[X]) : subspaceFinset F k E ⊆ degreeLTFinset F k := by
  rw [subspaceFinset_def]; exact @Finset.filter_subset _ _ (Classical.decPred _) _

/-- Membership characterization for `subspaceFinset`. -/
@[simp]
theorem mem_subspaceFinset {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} {f : F[X]} :
    f ∈ subspaceFinset F k E ↔ f ∈ Polynomial.degreeLT F k ∧ f ∈ E := by
  rw [subspaceFinset_def, @Finset.mem_filter _ _ (Classical.decPred _), mem_degreeLTFinset]

/-- When `E ≤ Polynomial.degreeLT F k`, membership in `subspaceFinset F k E` is `f ∈ E`. -/
theorem mem_subspaceFinset_of_le {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) {f : F[X]} :
    f ∈ subspaceFinset F k E ↔ f ∈ E := by
  rw [mem_subspaceFinset]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hE h, h⟩⟩

/-- When `E ≤ Polynomial.degreeLT F k`, `(subspaceFinset F k E).card = q ^ Module.finrank F E`. -/
theorem card_subspaceFinset {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) :
    (subspaceFinset F k E).card = Fintype.card F ^ Module.finrank F E := by
  have hfinE : FiniteDimensional F E :=
    Module.Finite.of_injective (Submodule.inclusion hE) (Submodule.inclusion_injective hE)
  let b := Module.finBasis F E
  have hbij : (subspaceFinset F k E).card =
      (Finset.univ : Finset (Fin (Module.finrank F E) → F)).card := by
    symm
    refine Finset.card_bij (fun v _ ↦ (b.equivFun.symm v : F[X]))
      (fun v _ ↦ (mem_subspaceFinset_of_le hE).mpr (b.equivFun.symm v).2)
      (fun _ _ _ _ h ↦ b.equivFun.symm.injective (Subtype.ext h)) (fun f hf ↦ ?_)
    exact ⟨b.equivFun ⟨f, (mem_subspaceFinset_of_le hE).mp hf⟩, Finset.mem_univ _,
      by rw [b.equivFun.symm_apply_apply]⟩
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- Finite set of elements of `(E ⊓ degreeLT F k) ⊔ span {c}` over a finite field `F`. -/
def spanJoinFinset (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) : Finset F[X] :=
  @Finset.image _ _ (Classical.decEq _) (fun p : F[X] × F ↦ p.1 + p.2 • c)
    (subspaceFinset F k E ×ˢ (Finset.univ : Finset F))

/-- Unfolding formula for `spanJoinFinset`. -/
theorem spanJoinFinset_def (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) :
    spanJoinFinset F k E c = @Finset.image _ _ (Classical.decEq _)
      (fun p : F[X] × F ↦ p.1 + p.2 • c) (subspaceFinset F k E ×ˢ Finset.univ) := (rfl)

/-- `subspaceFinset F k E` is contained in `spanJoinFinset F k E c`. -/
theorem subspaceFinset_subset_spanJoinFinset (F : Type*) [Field F] [Fintype F] (k : ℕ)
    (E : Submodule F F[X]) (c : F[X]) :
    subspaceFinset F k E ⊆ spanJoinFinset F k E c := by
  intro f hf
  rw [spanJoinFinset_def, @Finset.mem_image _ _ (Classical.decEq _)]
  exact ⟨(f, 0), Finset.mem_product.mpr ⟨hf, Finset.mem_univ _⟩, by simp⟩

/-- When `E ≤ Polynomial.degreeLT F k`, `spanJoinFinset F k E c` represents `E ⊔ span {c}`. -/
theorem mem_spanJoinFinset {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) {c f : F[X]} :
    f ∈ spanJoinFinset F k E c ↔ f ∈ E ⊔ Submodule.span F {c} := by
  rw [spanJoinFinset_def, @Finset.mem_image _ _ (Classical.decEq _)]
  constructor
  · rintro ⟨⟨e, a⟩, hmem, rfl⟩
    rw [Finset.mem_product, mem_subspaceFinset_of_le hE] at hmem
    exact Submodule.add_mem _ (Submodule.mem_sup_left hmem.1)
      (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.subset_span rfl)))
  · intro hf
    obtain ⟨e, he, s, hs, rfl⟩ := Submodule.mem_sup.mp hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
    exact ⟨(e, a), Finset.mem_product.mpr ⟨(mem_subspaceFinset_of_le hE).mpr he,
      Finset.mem_univ _⟩, rfl⟩

/-- Finite set of triples `(f₁, f₂, f₃)` with entries in `subspaceFinset F k E`. -/
def subspaceTripleSet (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X]) :
    Finset (F[X] × F[X] × F[X]) :=
  subspaceFinset F k E ×ˢ (subspaceFinset F k E ×ˢ subspaceFinset F k E)

/-- Unfolding formula for `subspaceTripleSet`. -/
theorem subspaceTripleSet_def (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X]) :
    subspaceTripleSet F k E =
      subspaceFinset F k E ×ˢ (subspaceFinset F k E ×ˢ subspaceFinset F k E) := (rfl)

/-- Membership characterization for `subspaceTripleSet`. -/
@[simp]
theorem mem_subspaceTripleSet {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} {x : F[X] × F[X] × F[X]} :
    x ∈ subspaceTripleSet F k E ↔
      x.1 ∈ subspaceFinset F k E ∧ x.2.1 ∈ subspaceFinset F k E ∧
        x.2.2 ∈ subspaceFinset F k E := by
  rw [subspaceTripleSet_def, Finset.mem_product, Finset.mem_product]

/-- When `E ≤ Polynomial.degreeLT F k`, membership in `subspaceTripleSet F k E` is `E³`. -/
theorem mem_subspaceTripleSet_of_le {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) {x : F[X] × F[X] × F[X]} :
    x ∈ subspaceTripleSet F k E ↔ x.1 ∈ E ∧ x.2.1 ∈ E ∧ x.2.2 ∈ E := by
  simp only [mem_subspaceTripleSet, mem_subspaceFinset_of_le hE]

/-- When `E ≤ Polynomial.degreeLT F k`, `(subspaceTripleSet F k E).card = q ^ (3 * finrank E)`. -/
theorem card_subspaceTripleSet {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) :
    (subspaceTripleSet F k E).card = Fintype.card F ^ (3 * Module.finrank F E) := by
  rw [subspaceTripleSet_def, Finset.card_product, Finset.card_product, card_subspaceFinset hE,
    ← pow_add, ← pow_add]
  congr 1; omega

/-- High-dimension triple set `\Psi`: triples `(f₁, f₂, f₃) ∈ R³` satisfying
`2 * k + 2 < finrank F (mulSubspace (span {f₁, f₂, f₃}) R)`. -/
def highDimTripleSet (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) : Finset (F[X] × F[X] × F[X]) :=
  @Finset.filter _ (fun x : F[X] × F[X] × F[X] ↦
      2 * k + 2 < Module.finrank F
        (Polynomial.mulSubspace (Submodule.span F {x.1, x.2.1, x.2.2})
          (E ⊔ Submodule.span F {c})))
    (Classical.decPred _)
    (spanJoinFinset F k E c ×ˢ (spanJoinFinset F k E c ×ˢ spanJoinFinset F k E c))

/-- Unfolding formula for `highDimTripleSet`. -/
theorem highDimTripleSet_def (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) :
    highDimTripleSet F k E c = @Finset.filter _ (fun x : F[X] × F[X] × F[X] ↦
        2 * k + 2 < Module.finrank F
          (Polynomial.mulSubspace (Submodule.span F {x.1, x.2.1, x.2.2})
            (E ⊔ Submodule.span F {c})))
      (Classical.decPred _)
      (spanJoinFinset F k E c ×ˢ (spanJoinFinset F k E c ×ˢ spanJoinFinset F k E c)) := (rfl)

/-- Membership characterization for `highDimTripleSet`. -/
@[simp]
theorem mem_highDimTripleSet {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} {c : F[X]} {x : F[X] × F[X] × F[X]} :
    x ∈ highDimTripleSet F k E c ↔
      x.1 ∈ spanJoinFinset F k E c ∧ x.2.1 ∈ spanJoinFinset F k E c ∧
        x.2.2 ∈ spanJoinFinset F k E c ∧
        2 * k + 2 < Module.finrank F
          (Polynomial.mulSubspace (Submodule.span F {x.1, x.2.1, x.2.2})
            (E ⊔ Submodule.span F {c})) := by
  rw [highDimTripleSet_def, @Finset.mem_filter _ _ (Classical.decPred _),
    Finset.mem_product, Finset.mem_product]; tauto

/-- Bad triple set `\Gamma`: triples `(f₁, f₂, f₃) ∈ R³ \ E³` satisfying
`finrank F (mulSubspace (span {f₁, f₂, f₃}) R) ≤ 2 * k + 2`. -/
def badTripleSet (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) : Finset (F[X] × F[X] × F[X]) :=
  @Finset.filter _ (fun x : F[X] × F[X] × F[X] ↦
      ¬ (x.1 ∈ E ∧ x.2.1 ∈ E ∧ x.2.2 ∈ E) ∧
      Module.finrank F (Polynomial.mulSubspace (Submodule.span F {x.1, x.2.1, x.2.2})
        (E ⊔ Submodule.span F {c})) ≤ 2 * k + 2)
    (Classical.decPred _)
    (spanJoinFinset F k E c ×ˢ (spanJoinFinset F k E c ×ˢ spanJoinFinset F k E c))

/-- Unfolding formula for `badTripleSet`. -/
theorem badTripleSet_def (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) :
    badTripleSet F k E c = @Finset.filter _ (fun x : F[X] × F[X] × F[X] ↦
        ¬ (x.1 ∈ E ∧ x.2.1 ∈ E ∧ x.2.2 ∈ E) ∧
        Module.finrank F (Polynomial.mulSubspace (Submodule.span F {x.1, x.2.1, x.2.2})
          (E ⊔ Submodule.span F {c})) ≤ 2 * k + 2)
      (Classical.decPred _)
      (spanJoinFinset F k E c ×ˢ (spanJoinFinset F k E c ×ˢ spanJoinFinset F k E c)) := (rfl)

/-- Membership characterization for `badTripleSet`. -/
@[simp]
theorem mem_badTripleSet {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} {c : F[X]} {x : F[X] × F[X] × F[X]} :
    x ∈ badTripleSet F k E c ↔
      x.1 ∈ spanJoinFinset F k E c ∧ x.2.1 ∈ spanJoinFinset F k E c ∧
        x.2.2 ∈ spanJoinFinset F k E c ∧ ¬ (x.1 ∈ E ∧ x.2.1 ∈ E ∧ x.2.2 ∈ E) ∧
        Module.finrank F (Polynomial.mulSubspace (Submodule.span F {x.1, x.2.1, x.2.2})
          (E ⊔ Submodule.span F {c})) ≤ 2 * k + 2 := by
  rw [badTripleSet_def, @Finset.mem_filter _ _ (Classical.decPred _),
    Finset.mem_product, Finset.mem_product]; tauto

/-- Restricted bad triple set `\Gamma_0`: triples in `badTripleSet F k E c` whose first two
coordinates `f₁, f₂` lie in `E`. -/
def badTripleFixTwoSet (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) : Finset (F[X] × F[X] × F[X]) :=
  @Finset.filter _ (fun x : F[X] × F[X] × F[X] ↦ x.1 ∈ E ∧ x.2.1 ∈ E)
    (Classical.decPred _) (badTripleSet F k E c)

/-- Unfolding formula for `badTripleFixTwoSet`. -/
theorem badTripleFixTwoSet_def (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) :
    badTripleFixTwoSet F k E c = @Finset.filter _
      (fun x : F[X] × F[X] × F[X] ↦ x.1 ∈ E ∧ x.2.1 ∈ E)
      (Classical.decPred _) (badTripleSet F k E c) := (rfl)

/-- Membership characterization for `badTripleFixTwoSet`. -/
@[simp]
theorem mem_badTripleFixTwoSet {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} {c : F[X]} {x : F[X] × F[X] × F[X]} :
    x ∈ badTripleFixTwoSet F k E c ↔ x ∈ badTripleSet F k E c ∧ x.1 ∈ E ∧ x.2.1 ∈ E := by
  rw [badTripleFixTwoSet_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- `badTripleFixTwoSet F k E c` is a subset of `badTripleSet F k E c`. -/
theorem badTripleFixTwoSet_subset (F : Type*) [Field F] [Fintype F] (k : ℕ)
    (E : Submodule F F[X]) (c : F[X]) : badTripleFixTwoSet F k E c ⊆ badTripleSet F k E c := by
  rw [badTripleFixTwoSet_def]; exact @Finset.filter_subset _ _ (Classical.decPred _) _

/-- `subspaceTripleSet F k E` and `badTripleSet F k E c` are disjoint. -/
theorem disjoint_subspaceTripleSet_badTripleSet (F : Type*) [Field F] [Fintype F] (k : ℕ)
    (E : Submodule F F[X]) (c : F[X]) :
    Disjoint (subspaceTripleSet F k E) (badTripleSet F k E c) := by
  rw [Finset.disjoint_left]
  intro x hxE hxG
  rw [mem_subspaceTripleSet] at hxE; rw [mem_badTripleSet] at hxG
  exact hxG.2.2.2.1 ⟨(mem_subspaceFinset.mp hxE.1).2, (mem_subspaceFinset.mp hxE.2.1).2,
    (mem_subspaceFinset.mp hxE.2.2).2⟩

/-- `subspaceTripleSet F k E` and `badTripleFixTwoSet F k E c` are disjoint. -/
theorem disjoint_subspaceTripleSet_badTripleFixTwoSet (F : Type*) [Field F] [Fintype F] (k : ℕ)
    (E : Submodule F F[X]) (c : F[X]) :
    Disjoint (subspaceTripleSet F k E) (badTripleFixTwoSet F k E c) :=
  (disjoint_subspaceTripleSet_badTripleSet F k E c).mono_right
    (badTripleFixTwoSet_subset F k E c)

/-- When `E ≤ Polynomial.degreeLT F k`, `subspaceTripleSet F k E` and `highDimTripleSet F k E c`
are disjoint. -/
theorem disjoint_subspaceTripleSet_highDimTripleSet (F : Type*) [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) (c : F[X]) :
    Disjoint (subspaceTripleSet F k E) (highDimTripleSet F k E c) := by
  rw [Finset.disjoint_left]
  intro x hxE hxH
  rw [mem_subspaceTripleSet_of_le hE] at hxE; rw [mem_highDimTripleSet] at hxH
  have hle := subspace_mul_triple_finrank_le hE c hxE.1 hxE.2.1 hxE.2.2
  omega

/-- `badTripleSet F k E c` and `highDimTripleSet F k E c` are disjoint. -/
theorem disjoint_badTripleSet_highDimTripleSet (F : Type*) [Field F] [Fintype F] (k : ℕ)
    (E : Submodule F F[X]) (c : F[X]) :
    Disjoint (badTripleSet F k E c) (highDimTripleSet F k E c) := by
  rw [Finset.disjoint_left]
  intro x hxG hxH
  rw [mem_badTripleSet] at hxG; rw [mem_highDimTripleSet] at hxH; omega

/-- Accepted initial triples `E³ ⊔ \Gamma`. -/
def acceptedInitialSet (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) : Finset (F[X] × F[X] × F[X]) :=
  (subspaceTripleSet F k E).disjUnion (badTripleSet F k E c)
    (disjoint_subspaceTripleSet_badTripleSet F k E c)

/-- Defining partition of `acceptedInitialSet`. -/
theorem acceptedInitialSet_def (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) :
    acceptedInitialSet F k E c = (subspaceTripleSet F k E).disjUnion (badTripleSet F k E c)
      (disjoint_subspaceTripleSet_badTripleSet F k E c) := (rfl)

/-- Cardinality of `acceptedInitialSet` equals `|E³| + |\Gamma|`. -/
@[simp]
theorem card_acceptedInitialSet (F : Type*) [Field F] [Fintype F] (k : ℕ)
    (E : Submodule F F[X]) (c : F[X]) :
    (acceptedInitialSet F k E c).card =
      (subspaceTripleSet F k E).card + (badTripleSet F k E c).card := Finset.card_disjUnion _ _ _

/-- Accepted append triples `E³ ⊔ \Gamma_0`. -/
def acceptedAppendSet (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) : Finset (F[X] × F[X] × F[X]) :=
  (subspaceTripleSet F k E).disjUnion (badTripleFixTwoSet F k E c)
    (disjoint_subspaceTripleSet_badTripleFixTwoSet F k E c)

/-- Defining partition of `acceptedAppendSet`. -/
theorem acceptedAppendSet_def (F : Type*) [Field F] [Fintype F] (k : ℕ) (E : Submodule F F[X])
    (c : F[X]) :
    acceptedAppendSet F k E c = (subspaceTripleSet F k E).disjUnion (badTripleFixTwoSet F k E c)
      (disjoint_subspaceTripleSet_badTripleFixTwoSet F k E c) := (rfl)

/-- Cardinality of `acceptedAppendSet` equals `|E³| + |\Gamma_0|`. -/
@[simp]
theorem card_acceptedAppendSet (F : Type*) [Field F] [Fintype F] (k : ℕ)
    (E : Submodule F F[X]) (c : F[X]) :
    (acceptedAppendSet F k E c).card =
      (subspaceTripleSet F k E).card + (badTripleFixTwoSet F k E c).card :=
  Finset.card_disjUnion _ _ _

/-- Full partition `R³ = E³ ⊔ \Gamma ⊔ \Psi` when `E ≤ Polynomial.degreeLT F k`. -/
theorem partition_tripleSet (F : Type*) [Field F] [Fintype F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) (c : F[X]) :
    (acceptedInitialSet F k E c).disjUnion (highDimTripleSet F k E c) (by
      rw [acceptedInitialSet_def, Finset.disjoint_left]
      intro x hxA hxH
      rcases Finset.mem_disjUnion.mp hxA with hxE | hxG
      · exact Finset.disjoint_left.mp
          (disjoint_subspaceTripleSet_highDimTripleSet F hE c) hxE hxH
      · exact Finset.disjoint_left.mp
          (disjoint_badTripleSet_highDimTripleSet F k E c) hxG hxH) =
      spanJoinFinset F k E c ×ˢ (spanJoinFinset F k E c ×ˢ spanJoinFinset F k E c) := by
  ext x
  rw [Finset.mem_disjUnion, acceptedInitialSet_def, Finset.mem_disjUnion,
    mem_subspaceTripleSet_of_le hE, mem_badTripleSet, mem_highDimTripleSet,
    Finset.mem_product, Finset.mem_product]
  constructor
  · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3, _⟩) | ⟨h1, h2, h3, _⟩)
    · exact ⟨subspaceFinset_subset_spanJoinFinset F k E c ((mem_subspaceFinset_of_le hE).mpr h1),
        subspaceFinset_subset_spanJoinFinset F k E c ((mem_subspaceFinset_of_le hE).mpr h2),
        subspaceFinset_subset_spanJoinFinset F k E c ((mem_subspaceFinset_of_le hE).mpr h3)⟩
    · exact ⟨h1, h2, h3⟩
    · exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases hE3 : x.1 ∈ E ∧ x.2.1 ∈ E ∧ x.2.2 ∈ E
    · exact Or.inl (Or.inl hE3)
    · by_cases hdim : 2 * k + 2 < Module.finrank F
          (Polynomial.mulSubspace (Submodule.span F {x.1, x.2.1, x.2.2})
            (E ⊔ Submodule.span F {c}))
      · exact Or.inr ⟨h1, h2, h3, hdim⟩
      · exact Or.inl (Or.inr ⟨h1, h2, h3, hE3, Nat.le_of_not_lt hdim⟩)

/-- Good pair set `\mathcal{G}`: pairs `(f, g) ∈ F[X]_{<k} × F[X]_{<k}` satisfying
`SatisfiesGcdCond k t f g`. -/
def goodPairSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k t : ℕ) :
    Finset (F[X] × F[X]) :=
  @Finset.filter _ (fun fg : F[X] × F[X] ↦ SatisfiesGcdCond k t fg.1 fg.2)
    (Classical.decPred _) (degreeLTFinset F k ×ˢ degreeLTFinset F k)

/-- Unfolding formula for `goodPairSet`. -/
theorem goodPairSet_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k t : ℕ) :
    goodPairSet F k t = @Finset.filter _ (fun fg : F[X] × F[X] ↦ SatisfiesGcdCond k t fg.1 fg.2)
      (Classical.decPred _) (degreeLTFinset F k ×ˢ degreeLTFinset F k) := (rfl)

/-- Membership characterization for `goodPairSet`. -/
@[simp]
theorem mem_goodPairSet {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k t : ℕ}
    {fg : F[X] × F[X]} :
    fg ∈ goodPairSet F k t ↔ SatisfiesGcdCond k t fg.1 fg.2 := by
  rw [goodPairSet_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product,
    mem_degreeLTFinset, mem_degreeLTFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩⟩

/-- Subspace good pair set `\mathcal{G}_E`: pairs `(f, g) ∈ E × E` (restricted to
`degreeLT F k`) satisfying `SatisfiesGcdCond k t f g`. -/
def goodPairSubspaceSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k t : ℕ)
    (E : Submodule F F[X]) : Finset (F[X] × F[X]) :=
  @Finset.filter _ (fun fg : F[X] × F[X] ↦ SatisfiesGcdCond k t fg.1 fg.2)
    (Classical.decPred _) (subspaceFinset F k E ×ˢ subspaceFinset F k E)

/-- Unfolding formula for `goodPairSubspaceSet`. -/
theorem goodPairSubspaceSet_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k t : ℕ)
    (E : Submodule F F[X]) :
    goodPairSubspaceSet F k t E =
      @Finset.filter _ (fun fg : F[X] × F[X] ↦ SatisfiesGcdCond k t fg.1 fg.2)
        (Classical.decPred _) (subspaceFinset F k E ×ˢ subspaceFinset F k E) := (rfl)

/-- Membership characterization for `goodPairSubspaceSet`. -/
@[simp]
theorem mem_goodPairSubspaceSet {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k t : ℕ}
    {E : Submodule F F[X]} {fg : F[X] × F[X]} :
    fg ∈ goodPairSubspaceSet F k t E ↔
      fg.1 ∈ E ∧ fg.2 ∈ E ∧ SatisfiesGcdCond k t fg.1 fg.2 := by
  rw [goodPairSubspaceSet_def, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product,
    mem_subspaceFinset, mem_subspaceFinset]
  exact ⟨fun h ↦ ⟨h.1.1.2, h.1.2.2, h.2⟩,
    fun h ↦ ⟨⟨⟨h.2.2.1, h.1⟩, ⟨h.2.2.2.1, h.2.1⟩⟩, h.2.2⟩⟩

/-- `goodPairSubspaceSet F k t E` equals `(subspaceFinset F k E ×ˢ subspaceFinset F k E) ∩`
`goodPairSet F k t`. -/
theorem goodPairSubspaceSet_eq_inter (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (k t : ℕ) (E : Submodule F F[X]) :
    goodPairSubspaceSet F k t E =
      (subspaceFinset F k E ×ˢ subspaceFinset F k E) ∩ goodPairSet F k t := by
  ext fg
  rw [Finset.mem_inter, Finset.mem_product, mem_goodPairSubspaceSet, mem_goodPairSet,
    mem_subspaceFinset, mem_subspaceFinset]
  exact ⟨fun h ↦ ⟨⟨⟨h.2.2.1, h.1⟩, ⟨h.2.2.2.1, h.2.1⟩⟩, h.2.2⟩,
    fun h ↦ ⟨h.1.1.2, h.1.2.2, h.2⟩⟩

/-- **Exact degree and GCD-degree counts**: specializes
`PaperLib.FieldTheory.Finite.PolynomialCoprimality` to `\mathcal{A}(s, u)`,
`\mathcal{B}(s, u, i)`, and boundary `\mathcal{B}(s, u, \min(s, u))`. -/
theorem lem_counting (F : Type*) [Field F] [Fintype F] [DecidableEq F] (s u i : ℕ) :
    (Polynomial.polysOfExactDegree F s ×ˢ Polynomial.polysOfExactDegree F u).card =
      (Fintype.card F - 1) ^ 2 * Fintype.card F ^ (s + u) ∧
    (1 ≤ s → 1 ≤ u → (Polynomial.gcdDegreeEqPairs F s u 0).card =
      (Fintype.card F - 1) ^ 3 * Fintype.card F ^ (s + u - 1)) ∧
    (1 ≤ s → 1 ≤ u → (Polynomial.nonCoprimePairsOfExactDegree F s u).card =
      (Fintype.card F - 1) ^ 2 * Fintype.card F ^ (s + u - 1)) ∧
    (i < min s u → (Polynomial.gcdDegreeEqPairs F s u i).card =
      (Fintype.card F - 1) ^ 3 * Fintype.card F ^ (s + u - i - 1)) ∧
    (Polynomial.gcdDegreeEqPairs F s u (min s u)).card =
      (Fintype.card F - 1) ^ 2 * Fintype.card F ^ max s u := by
  refine ⟨?_, ?_, ?_, ?_, Polynomial.card_gcdDegreeEqPairs_min F s u⟩
  · rw [Finset.card_product, Polynomial.card_polysOfExactDegree,
      Polynomial.card_polysOfExactDegree, pow_add]; ring
  · intro hs hu; simpa using Polynomial.card_gcdDegreeEqPairs_of_lt F (show 0 < min s u by omega)
  · intro hs hu; exact Polynomial.card_nonCoprimePairsOfExactDegree F hs hu
  · intro hi; exact Polynomial.card_gcdDegreeEqPairs_of_lt F hi

/-- **Small GCD probability**: sharp interior formula for
`j < min s u` and boundary `1` for `min s u ≤ j`. -/
theorem lem_small_gcd_prob (F : Type*) [Field F] [Fintype F] [DecidableEq F] (s u j : ℕ) :
    (j < min s u →
      ((Polynomial.gcdDegreeLePairs F s u j).card : ℝ) /
        ((Polynomial.polysOfExactDegree F s ×ˢ Polynomial.polysOfExactDegree F u).card : ℝ) =
        1 - ((Fintype.card F : ℝ)⁻¹) ^ (j + 1)) ∧
    (min s u ≤ j →
      ((Polynomial.gcdDegreeLePairs F s u j).card : ℝ) /
        ((Polynomial.polysOfExactDegree F s ×ˢ Polynomial.polysOfExactDegree F u).card : ℝ) =
        1) :=
  ⟨fun hj ↦ Polynomial.prob_gcdDegreeLePairs_of_lt F hj,
   fun hj ↦ Polynomial.prob_gcdDegreeLePairs_of_min_le F hj⟩

end Definitions

/-! ### Reduction lemma and 3-stratum pivot automorphism bound -/

section ReductionAndPivot

private theorem finrank_mul_triple_E_le_R {F : Type*} [Field F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) (c : F[X]) (f₁ f₂ f₃ : F[X]) :
    Module.finrank F (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) E) ≤
      Module.finrank F
        (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃}) (E ⊔ Submodule.span F {c})) := by
  have : FiniteDimensional F E :=
    Module.Finite.of_injective (Submodule.inclusion hE) (Submodule.inclusion_injective hE)
  have : FiniteDimensional F (Submodule.span F ({c} : Set F[X])) :=
    FiniteDimensional.span_of_finite F (Set.finite_singleton c)
  have : FiniteDimensional F (E ⊔ Submodule.span F {c} : Submodule F F[X]) := by
    let φ : E × Submodule.span F ({c} : Set F[X]) →ₗ[F]
        (E ⊔ Submodule.span F {c} : Submodule F F[X]) :=
      { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem _
          (Submodule.mem_sup_left p.1.2) (Submodule.mem_sup_right p.2.2)⟩
        map_add' := fun p q ↦ by ext; simp [add_add_add_comm]
        map_smul' := fun r p ↦ by ext; simp [smul_add] }
    refine Module.Finite.of_surjective φ ?_
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have : FiniteDimensional F (Submodule.span F ({f₁, f₂, f₃} : Set F[X])) :=
    FiniteDimensional.span_of_finite F (((Set.finite_singleton _).insert _).insert _)
  exact Submodule.finrank_mono (Polynomial.mulSubspace_mono le_rfl le_sup_left)

/-- **Remark**: if `1 ≤ t`, `E ≤ Polynomial.degreeLT F k` has codimension
one (`finrank F E = k - 1`), `c ≠ 0` has degree `k - 1 + t`, `f₁ ∈ R \ E`, `f₂, f₃ ∈ E`, and
`SatisfiesGcdCond k t f₂ f₃`, then `2 * k + 2 < finrank F (mulSubspace {f₁, f₂, f₃} R)`. -/
theorem remark_reduction {F : Type*} [Field F] [DecidableEq F] {k t : ℕ} (ht : 1 ≤ t)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) {f₁ f₂ f₃ : F[X]}
    (hf₁R : f₁ ∈ E ⊔ Submodule.span F {c}) (hf₁E : f₁ ∉ E)
    (hf₂ : f₂ ∈ E) (hf₃ : f₃ ∈ E) (hgcd : SatisfiesGcdCond k t f₂ f₃) :
    2 * k + 2 < Module.finrank F
      (Polynomial.mulSubspace (Submodule.span F {f₁, f₂, f₃})
        (E ⊔ Submodule.span F {c})) := by
  have hne := ne_zero_of_satisfiesGcdCond hgcd
  rcases hgcd with ⟨hf₂deg, hf₃deg, hlt⟩
  have hpair_eq := finrank_mul_span_pair_degreeLT_eq hf₂deg hf₃deg (Or.inl hne.1)
  have hsup_ge := finrank_mul_subspace_sup_ge hE hEdim f₂ f₃
  have htri_ge := finrank_triple_mul_E_ge ht hE hEdim hc0 hcdeg hf₁R hf₁E hf₂ hf₃
  have hmono := finrank_mul_triple_E_le_R hE c f₁ f₂ f₃
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    subst hk'
    rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf₂deg
    exact hne.1 (Polynomial.degree_eq_bot.mp (by
      cases hd : f₂.degree with
      | bot => rfl
      | coe d => rw [hd] at hf₂deg; exact absurd hf₂deg (not_lt.mpr (Nat.cast_nonneg d))))
  by_cases hkt : k < t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hkt h] at hlt
    have h1 := htri_ge.1 hkt.le; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkt] at hlt
    rcases eq_or_lt_of_le (not_lt.mp hkt) with rfl | htk
    · have h1 := htri_ge.1 le_rfl; omega
    · have h1 := htri_ge.2 htk; omega

/-- Under the hypotheses of `remark_reduction` over a finite field `F`, `(f₁, f₂, f₃)` belongs to
`highDimTripleSet F k E c`. -/
theorem mem_highDimTripleSet_of_gcdCond {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k t : ℕ} (ht : 1 ≤ t) {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) {f₁ f₂ f₃ : F[X]}
    (hf₁R : f₁ ∈ E ⊔ Submodule.span F {c}) (hf₁E : f₁ ∉ E)
    (hf₂ : f₂ ∈ E) (hf₃ : f₃ ∈ E) (hgcd : SatisfiesGcdCond k t f₂ f₃) :
    (f₁, f₂, f₃) ∈ highDimTripleSet F k E c := by
  rw [mem_highDimTripleSet]
  exact ⟨(mem_spanJoinFinset hE).mpr hf₁R,
    (mem_spanJoinFinset hE).mpr (Submodule.mem_sup_left hf₂),
    (mem_spanJoinFinset hE).mpr (Submodule.mem_sup_left hf₃),
    remark_reduction ht hE hEdim hc0 hcdeg hf₁R hf₁E hf₂ hf₃ hgcd⟩

private lemma not_mem_of_natDegree_eq {F : Type*} [Field F] {k t : ℕ} (ht : 1 ≤ t)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) {c : F[X]}
    (hc0 : c ≠ 0) (hcdeg : c.natDegree = k - 1 + t) : c ∉ E := by
  intro hcE
  have hcLT := hE hcE
  rcases Nat.eq_zero_or_pos k with rfl | _
  · rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hcLT
    exact hc0 (Polynomial.degree_eq_bot.mp (by
      cases hd : c.degree with
      | bot => rfl
      | coe d => rw [hd] at hcLT; exact absurd hcLT (not_lt.mpr (Nat.cast_nonneg d))))
  · have hlt := (Polynomial.natDegree_lt_iff_degree_lt hc0).mpr (Polynomial.mem_degreeLT.mp hcLT)
    omega

private lemma unique_decomp_sup_span {F : Type*} [Field F] {E : Submodule F F[X]}
    {c : F[X]} (hcE : c ∉ E) {e₁ e₂ : F[X]} {a₁ a₂ : F} (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E)
    (heq : e₁ + a₁ • c = e₂ + a₂ • c) : e₁ = e₂ ∧ a₁ = a₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    have hdiff : (a₁ - a₂) • c = e₂ - e₁ := by
      calc (a₁ - a₂) • c = (e₁ + a₁ • c) - e₁ - a₂ • c := by rw [sub_smul]; abel
      _ = (e₂ + a₂ • c) - e₁ - a₂ • c := by rw [heq]
      _ = e₂ - e₁ := by abel
    have hc_mem : c ∈ E := by
      rw [show c = (a₁ - a₂)⁻¹ • (e₂ - e₁) by
        rw [← hdiff, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ he₂ he₁)
    exact hcE hc_mem
  subst ha
  exact ⟨add_right_cancel heq, rfl⟩

private lemma exists_decomp_sup_span {F : Type*} [Field F] {E : Submodule F F[X]}
    {c f : F[X]} (hf : f ∈ E ⊔ Submodule.span F {c}) :
    ∃ p : F[X] × F, p.1 ∈ E ∧ f = p.1 + p.2 • c := by
  obtain ⟨e, he, s, hs, rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hs
  exact ⟨(e, a), he, rfl⟩

private def decompPair {F : Type*} [Field F] (E : Submodule F F[X]) (c f : F[X]) : F[X] × F :=
  @dite _ (f ∈ E ⊔ Submodule.span F {c}) (Classical.propDecidable _)
    (fun hf ↦ Classical.choose (exists_decomp_sup_span hf)) (fun _ ↦ (0, 0))

private lemma decompPair_spec {F : Type*} [Field F] {E : Submodule F F[X]} {c f : F[X]}
    (hf : f ∈ E ⊔ Submodule.span F {c}) :
    (decompPair E c f).1 ∈ E ∧ f = (decompPair E c f).1 + (decompPair E c f).2 • c := by
  have hdef : decompPair E c f = Classical.choose (exists_decomp_sup_span hf) := by
    rw [decompPair]; split_ifs; rfl
  rw [hdef]
  exact Classical.choose_spec (exists_decomp_sup_span hf)

private lemma decompPair_snd_eq_zero_iff {F : Type*} [Field F] {E : Submodule F F[X]}
    {c : F[X]} (hcE : c ∉ E) {f : F[X]} (hf : f ∈ E ⊔ Submodule.span F {c}) :
    (decompPair E c f).2 = 0 ↔ f ∈ E := by
  obtain ⟨he, hfeq⟩ := decompPair_spec hf
  exact ⟨fun h0 ↦ by rw [hfeq, h0, zero_smul, add_zero]; exact he,
    fun hfE ↦ (unique_decomp_sup_span hcE he hfE (by rw [← hfeq, zero_smul, add_zero])).2⟩

private lemma span_triple_pivot_eq {F : Type*} [Field F] (a b : F) (f₁ f₂ f₃ : F[X]) :
    Submodule.span F ({f₁, f₂ - a • f₁, f₃ - b • f₁} : Set F[X]) =
      Submodule.span F ({f₁, f₂, f₃} : Set F[X]) := by
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> intro x hx <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  · rcases hx with h | h | h <;> rw [h]
    · exact Submodule.subset_span (by simp)
    · exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
    · exact Submodule.sub_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
  · rcases hx with h | h | h <;> rw [h]
    · exact Submodule.subset_span (by simp)
    · rw [show f₂ = (f₂ - a • f₁) + a • f₁ by abel]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
    · rw [show f₃ = (f₃ - b • f₁) + b • f₁ by abel]
      exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))

private lemma sub_smul_mem_E {F : Type*} [Field F] {E : Submodule F F[X]} {c f g : F[X]}
    (hf : f ∈ E ⊔ Submodule.span F {c}) (hg : g ∈ E ⊔ Submodule.span F {c})
    (ha : (decompPair E c f).2 ≠ 0) :
    g - ((decompPair E c g).2 / (decompPair E c f).2) • f ∈ E := by
  obtain ⟨hef, hfeq⟩ := decompPair_spec hf
  obtain ⟨heg, hgeq⟩ := decompPair_spec hg
  have heq : g - ((decompPair E c g).2 / (decompPair E c f).2) • f =
      (decompPair E c g).1 -
        ((decompPair E c g).2 / (decompPair E c f).2) • (decompPair E c f).1 := by
    nth_rw 1 [hgeq]; nth_rw 2 [hfeq]; rw [smul_add, smul_smul, div_mul_cancel₀ _ ha]; abel
  rw [heq]; exact Submodule.sub_mem _ heg (Submodule.smul_mem _ _ hef)

private def pivotMap {F : Type*} [Field F] [DecidableEq F] (E : Submodule F F[X]) (c : F[X])
    (x : F[X] × F[X] × F[X]) : (F × F × F) × F[X] × F[X] × F[X] :=
  let p₁ := decompPair E c x.1; let p₂ := decompPair E c x.2.1; let p₃ := decompPair E c x.2.2
  if p₁.2 ≠ 0 then
    ((p₁.2, p₂.2, p₃.2), (p₁.1, x.2.1 - (p₂.2 / p₁.2) • x.1, x.2.2 - (p₃.2 / p₁.2) • x.1))
  else if p₂.2 ≠ 0 then ((p₁.2, p₂.2, p₃.2), (p₂.1, x.1, x.2.2 - (p₃.2 / p₂.2) • x.2.1))
  else ((p₁.2, p₂.2, p₃.2), (p₃.1, x.1, x.2.1))

private lemma pivotMap_injOn {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k) {c : F[X]} :
    Set.InjOn (pivotMap E c) (badTripleSet F k E c) := by
  rintro ⟨f₁, f₂, f₃⟩ hx ⟨g₁, g₂, g₃⟩ hy heq
  rw [Finset.mem_coe, mem_badTripleSet] at hx hy
  dsimp only at hx hy
  obtain ⟨_, hf₁eq⟩ := decompPair_spec ((mem_spanJoinFinset hE).mp hx.1)
  obtain ⟨_, hf₂eq⟩ := decompPair_spec ((mem_spanJoinFinset hE).mp hx.2.1)
  obtain ⟨_, hf₃eq⟩ := decompPair_spec ((mem_spanJoinFinset hE).mp hx.2.2.1)
  obtain ⟨_, hg₁eq⟩ := decompPair_spec ((mem_spanJoinFinset hE).mp hy.1)
  obtain ⟨_, hg₂eq⟩ := decompPair_spec ((mem_spanJoinFinset hE).mp hy.2.1)
  obtain ⟨_, hg₃eq⟩ := decompPair_spec ((mem_spanJoinFinset hE).mp hy.2.2.1)
  have hα : ((decompPair E c f₁).2, (decompPair E c f₂).2, (decompPair E c f₃).2) =
      ((decompPair E c g₁).2, (decompPair E c g₂).2, (decompPair E c g₃).2) := by
    have h1 := congrArg Prod.fst heq; dsimp only [pivotMap] at h1; split_ifs at h1 <;> exact h1
  have hα₁ : (decompPair E c f₁).2 = (decompPair E c g₁).2 := congrArg Prod.fst hα
  have hα₂ : (decompPair E c f₂).2 = (decompPair E c g₂).2 := congrArg (fun p ↦ p.2.1) hα
  have hα₃ : (decompPair E c f₃).2 = (decompPair E c g₃).2 := congrArg (fun p ↦ p.2.2) hα
  have h2 := congrArg Prod.snd heq; dsimp only [pivotMap] at h2
  by_cases ha₁ : (decompPair E c f₁).2 ≠ 0
  · have hb₁ : (decompPair E c g₁).2 ≠ 0 := hα₁ ▸ ha₁
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha₁ h,
      ite_eq_left_iff.mpr fun h ↦ absurd hb₁ h] at h2
    have hf₁g₁ : f₁ = g₁ := by rw [hf₁eq, hg₁eq, congrArg Prod.fst h2, hα₁]
    have hd₂ := congrArg (fun p ↦ p.2.1) h2; have hd₃ := congrArg (fun p ↦ p.2.2) h2
    dsimp only at hd₂ hd₃; rw [hf₁g₁, hα₂] at hd₂; rw [hf₁g₁, hα₃] at hd₃
    exact Prod.ext hf₁g₁ (Prod.ext (sub_left_inj.mp hd₂) (sub_left_inj.mp hd₃))
  · have hb₁ : ¬ (decompPair E c g₁).2 ≠ 0 := hα₁ ▸ ha₁
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha₁,
      ite_eq_right_iff.mpr fun h ↦ absurd h hb₁] at h2
    by_cases ha₂ : (decompPair E c f₂).2 ≠ 0
    · have hb₂ : (decompPair E c g₂).2 ≠ 0 := hα₂ ▸ ha₂
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ha₂ h,
        ite_eq_left_iff.mpr fun h ↦ absurd hb₂ h] at h2
      have hf₂g₂ : f₂ = g₂ := by rw [hf₂eq, hg₂eq, congrArg Prod.fst h2, hα₂]
      have hd₃ := congrArg (fun p ↦ p.2.2) h2; dsimp only at hd₃; rw [hf₂g₂, hα₃] at hd₃
      exact Prod.ext (congrArg (fun p ↦ p.2.1) h2) (Prod.ext hf₂g₂ (sub_left_inj.mp hd₃))
    · have hb₂ : ¬ (decompPair E c g₂).2 ≠ 0 := hα₂ ▸ ha₂
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha₂,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb₂] at h2
      exact Prod.ext (congrArg (fun p ↦ p.2.1) h2) (Prod.ext (congrArg (fun p ↦ p.2.2) h2)
        (by rw [hf₃eq, hg₃eq, congrArg Prod.fst h2, hα₃]))

private lemma pivotMap_mem_target {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k t : ℕ} (ht : 1 ≤ t) {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) {x : F[X] × F[X] × F[X]}
    (hx : x ∈ badTripleSet F k E c) :
    (pivotMap E c x).1 ≠ (0, 0, 0) ∧ (pivotMap E c x).2.1 ∈ subspaceFinset F k E ∧
      (pivotMap E c x).2.2 ∈
        (subspaceFinset F k E ×ˢ subspaceFinset F k E \ goodPairSubspaceSet F k t E) := by
  rcases x with ⟨f₁, f₂, f₃⟩; rw [mem_badTripleSet] at hx
  rcases hx with ⟨hf₁R, hf₂R, hf₃R, hnotE, hdim⟩
  rw [mem_spanJoinFinset hE] at hf₁R hf₂R hf₃R
  have hcE : c ∉ E := not_mem_of_natDegree_eq ht hE hc0 hcdeg
  obtain ⟨he₁, _⟩ := decompPair_spec hf₁R
  obtain ⟨he₂, _⟩ := decompPair_spec hf₂R
  obtain ⟨he₃, _⟩ := decompPair_spec hf₃R
  have hnot0 : ((decompPair E c f₁).2, (decompPair E c f₂).2, (decompPair E c f₃).2) ≠
      (0, 0, 0) := fun h0 ↦ hnotE
    ⟨(decompPair_snd_eq_zero_iff hcE hf₁R).mp (congrArg Prod.fst h0),
     (decompPair_snd_eq_zero_iff hcE hf₂R).mp (congrArg (fun p ↦ p.2.1) h0),
     (decompPair_snd_eq_zero_iff hcE hf₃R).mp (congrArg (fun p ↦ p.2.2) h0)⟩
  have hmem_pair : ∀ (piv g h : F[X]), piv ∈ E ⊔ Submodule.span F {c} → piv ∉ E →
      g ∈ E → h ∈ E → Submodule.span F ({piv, g, h} : Set F[X]) =
        Submodule.span F ({f₁, f₂, f₃} : Set F[X]) →
      (g, h) ∈ (subspaceFinset F k E ×ˢ subspaceFinset F k E \ goodPairSubspaceSet F k t E) := by
    intro piv g h hpivR hpivE hgE hhE hsp
    rw [Finset.mem_sdiff, Finset.mem_product, mem_subspaceFinset_of_le hE,
      mem_subspaceFinset_of_le hE, mem_goodPairSubspaceSet]
    refine ⟨⟨hgE, hhE⟩, fun hgood ↦ ?_⟩
    have hgt := remark_reduction ht hE hEdim hc0 hcdeg hpivR hpivE hgE hhE hgood.2.2
    rw [hsp] at hgt; dsimp only at hdim; omega
  dsimp only [pivotMap]
  by_cases ha₁ : (decompPair E c f₁).2 ≠ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha₁ h]
    refine ⟨hnot0, (mem_subspaceFinset_of_le hE).mpr he₁,
      hmem_pair f₁ _ _ hf₁R (fun h ↦ ha₁ ((decompPair_snd_eq_zero_iff hcE hf₁R).mpr h))
        (sub_smul_mem_E hf₁R hf₂R ha₁) (sub_smul_mem_E hf₁R hf₃R ha₁)
        (span_triple_pivot_eq _ _ f₁ f₂ f₃)⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha₁]
    have hf₁E : f₁ ∈ E := (decompPair_snd_eq_zero_iff hcE hf₁R).mp (not_not.mp ha₁)
    by_cases ha₂ : (decompPair E c f₂).2 ≠ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha₂ h]
      refine ⟨hnot0, (mem_subspaceFinset_of_le hE).mpr he₂,
        hmem_pair f₂ _ _ hf₂R (fun h ↦ ha₂ ((decompPair_snd_eq_zero_iff hcE hf₂R).mpr h))
          hf₁E (sub_smul_mem_E hf₂R hf₃R ha₂) ?_⟩
      nth_rw 1 [show f₁ = f₁ - (0 : F) • f₂ by simp]
      rw [span_triple_pivot_eq 0 ((decompPair E c f₃).2 / (decompPair E c f₂).2) f₂ f₁ f₃]
      congr 1; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha₂]
      have hf₂E : f₂ ∈ E := (decompPair_snd_eq_zero_iff hcE hf₂R).mp (not_not.mp ha₂)
      refine ⟨hnot0, (mem_subspaceFinset_of_le hE).mpr he₃,
        hmem_pair f₃ f₁ f₂ hf₃R (fun h ↦ hnotE ⟨hf₁E, hf₂E, h⟩) hf₁E hf₂E ?_⟩
      congr 1; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- **3-stratum pivot reduction bound on `|\Gamma|`**: for `1 ≤ t`, `E ≤ degreeLT F k` with
`finrank F E = k - 1`, `c ≠ 0` of degree `k - 1 + t`,
`(badTripleSet F k E c).card ≤ (q ^ 3 - 1) * q ^ (k - 1) * ((E × E \ G_E).card)`. -/
theorem card_badTripleSet_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k t : ℕ} (ht : 1 ≤ t) {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) :
    (badTripleSet F k E c).card ≤ (Fintype.card F ^ 3 - 1) * Fintype.card F ^ (k - 1) *
      ((subspaceFinset F k E ×ˢ subspaceFinset F k E \ goodPairSubspaceSet F k t E).card) := by
  let T : Finset ((F × F × F) × F[X] × F[X] × F[X]) :=
    (Finset.univ.erase (0, 0, 0)) ×ˢ (subspaceFinset F k E ×ˢ
      (subspaceFinset F k E ×ˢ subspaceFinset F k E \ goodPairSubspaceSet F k t E))
  have hle : (badTripleSet F k E c).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (pivotMap E c) (fun x hx ↦ ?_) (pivotMap_injOn hE)
    have htarg := pivotMap_mem_target ht hE hEdim hc0 hcdeg hx
    exact Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨htarg.1, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨htarg.2.1, htarg.2.2⟩⟩
  refine hle.trans_eq ?_
  simp only [T, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_prod, card_subspaceFinset hE, hEdim]
  ring

/-- **Fixed-two-coordinates pivot reduction bound on `|\Gamma_0|`**: under the same hypotheses,
`(badTripleFixTwoSet F k E c).card ≤ (q - 1) * q ^ (k - 1) * ((E × E \ G_E).card)`. -/
theorem card_badTripleSet_fix_two_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k t : ℕ} (ht : 1 ≤ t) {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) :
    (badTripleFixTwoSet F k E c).card ≤ (Fintype.card F - 1) * Fintype.card F ^ (k - 1) *
      ((subspaceFinset F k E ×ˢ subspaceFinset F k E \ goodPairSubspaceSet F k t E).card) := by
  let A : Finset (F × F × F) :=
    ((Finset.univ : Finset F).erase 0).image (fun a : F ↦ (0, 0, a))
  let T : Finset ((F × F × F) × F[X] × F[X] × F[X]) :=
    A ×ˢ (subspaceFinset F k E ×ˢ
      (subspaceFinset F k E ×ˢ subspaceFinset F k E \ goodPairSubspaceSet F k t E))
  have hcE : c ∉ E := not_mem_of_natDegree_eq ht hE hc0 hcdeg
  have hle : (badTripleFixTwoSet F k E c).card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (pivotMap E c) (fun x hx ↦ ?_)
      ((pivotMap_injOn hE).mono (Finset.coe_subset.mpr (badTripleFixTwoSet_subset F k E c)))
    rw [Finset.mem_coe, mem_badTripleFixTwoSet] at hx
    have hxG := hx.1; rw [mem_badTripleSet] at hxG
    have hα₁ : (decompPair E c x.1).2 = 0 :=
      (decompPair_snd_eq_zero_iff hcE ((mem_spanJoinFinset hE).mp hxG.1)).mpr hx.2.1
    have hα₂ : (decompPair E c x.2.1).2 = 0 :=
      (decompPair_snd_eq_zero_iff hcE ((mem_spanJoinFinset hE).mp hxG.2.1)).mpr hx.2.2
    have htarg := pivotMap_mem_target ht hE hEdim hc0 hcdeg hx.1
    have hfst : (pivotMap E c x).1 = (0, 0, (decompPair E c x.2.2).2) := by
      dsimp only [pivotMap]
      rw [hα₁, hα₂, ite_eq_right_iff.mpr fun h ↦ absurd rfl h,
        ite_eq_right_iff.mpr fun h ↦ absurd rfl h]
    have ha₃ : (decompPair E c x.2.2).2 ≠ 0 := fun h0 ↦ htarg.1 (by rw [hfst, h0])
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨htarg.2.1, htarg.2.2⟩⟩
    rw [hfst]; exact Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr ⟨ha₃, Finset.mem_univ _⟩, rfl⟩
  have hcardA : A.card = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg (fun p ↦ p.2.2) h),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  refine hle.trans_eq ?_
  simp only [T, Finset.card_product, hcardA, card_subspaceFinset hE, hEdim]; ring

end ReductionAndPivot

/-! ### Unconditional GCD density, transfer, and recovery probabilities -/

section DensityAndRecovery

private lemma nat_sum_union_le {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) (f : α → ℕ) :
    (s₁ ∪ s₂).sum f ≤ s₁.sum f + s₂.sum f :=
  calc
    (s₁ ∪ s₂).sum f ≤ (s₁ ∪ s₂).sum f + (s₁ ∩ s₂).sum f := Nat.le_add_right _ _
    _ = s₁.sum f + s₂.sum f := Finset.sum_union_inter

private lemma nat_sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℕ) : (s.biUnion t).sum f ≤ s.sum fun a ↦ (t a).sum f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (nat_sum_union_le _ _ _).trans (Nat.add_le_add_left ih _)

private lemma card_sdiff_gcdDegreeLePairs {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s u m : ℕ} (hm : m < max s u) (hdiff : max s u - m - 1 < min s u) :
    ((Polynomial.polysOfExactDegree F s ×ˢ Polynomial.polysOfExactDegree F u) \
        Polynomial.gcdDegreeLePairs F s u (max s u - m - 1)).card =
      (Fintype.card F - 1) ^ 2 * Fintype.card F ^ (min s u + m) := by
  have hsub : Polynomial.gcdDegreeLePairs F s u (max s u - m - 1) ⊆
      Polynomial.polysOfExactDegree F s ×ˢ Polynomial.polysOfExactDegree F u := by
    rw [Polynomial.gcdDegreeLePairs_def]; exact Finset.filter_subset _ _
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hqp : 1 ≤ Fintype.card F ^ (max s u - m - 1 + 1) := Nat.one_le_pow _ _ hq
  rw [Finset.card_sdiff_of_subset hsub]
  refine Nat.sub_eq_of_eq_add ?_
  rw [Finset.card_product, Polynomial.card_polysOfExactDegree,
    Polynomial.card_polysOfExactDegree, Polynomial.card_gcdDegreeLePairs_of_lt F hdiff]
  have hpowN : Fintype.card F ^ s * Fintype.card F ^ u =
      Fintype.card F ^ (min s u + m) * Fintype.card F ^ (max s u - m - 1 + 1) := by
    have hsm : s + u = min s u + max s u := (min_add_max s u).symm
    rw [← pow_add, ← pow_add, show min s u + m + (max s u - m - 1 + 1) = s + u by omega]
  rw [mul_mul_mul_comm, hpowN, show s + u - (max s u - m - 1) - 1 = min s u + m by
    have hsm : s + u = min s u + max s u := (min_add_max s u).symm; omega, ← sq]
  zify [hq, hqp]
  ring

private lemma sum_tele_Ico (q m len : ℕ) (hq : 1 ≤ q) :
    ∑ v ∈ Finset.range len, (q - 1) ^ 2 * q ^ (v + m) ≤ (q - 1) * q ^ (len + m) := by
  zify [hq]
  have hstep :
      ∑ v ∈ Finset.range len, ((q : ℤ) - 1) ^ 2 * (q : ℤ) ^ (v + m) =
        ((q : ℤ) - 1) * ∑ v ∈ Finset.range len,
          ((q : ℤ) ^ (v + 1 + m) - (q : ℤ) ^ (v + m)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [show v + 1 + m = v + m + 1 by omega, pow_succ']; ring
  rw [hstep, Finset.sum_range_sub (fun v ↦ (q : ℤ) ^ (v + m)) len, zero_add]
  have hq1 : (0 : ℤ) ≤ (q : ℤ) - 1 := by omega
  have hqm : (0 : ℤ) ≤ (q : ℤ) ^ m := by positivity
  nlinarith

private lemma sum_tele_outer (q k m : ℕ) (hq : 1 ≤ q) (hm : m ≤ k) :
    ∑ d ∈ Finset.Icc 1 m, (q - 1) * q ^ (k - d + m) ≤ q ^ (k + m) := by
  zify [hq]
  have hstep :
      ∑ d ∈ Finset.Icc 1 m, ((q : ℤ) - 1) * (q : ℤ) ^ (k - d + m) =
        ∑ d ∈ Finset.range m, ((q : ℤ) ^ (k + m - d) - (q : ℤ) ^ (k + m - (d + 1))) := by
    have hico : Finset.Icc 1 m = (Finset.range m).image (· + 1) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨hd1, hdm⟩ ↦ ⟨d - 1, by omega, by omega⟩, fun ⟨j, hjm, h⟩ ↦ by omega⟩
    rw [hico, Finset.sum_image (fun _ _ _ _ hab ↦ Nat.succ.inj hab)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.mem_range] at hd
    rw [show k - (d + 1) + m = k + m - (d + 1) by omega,
      show k + m - d = k + m - (d + 1) + 1 by omega, pow_succ']; ring
  rw [hstep, Finset.sum_range_sub' (fun d ↦ (q : ℤ) ^ (k + m - d)) m, Nat.sub_zero]
  have hqm : (0 : ℤ) ≤ (q : ℤ) ^ (k + m - m) := by positivity
  linarith

/-- **Main GCD density estimate**: unconditionally for ALL finite fields
`F` (`q := Fintype.card F ≥ 2`) and all `17 ≤ k`, `17 ≤ t`,
`((goodPairSet F k t).card : ℝ) / q ^ (2 * k) ≥ 1 - 1 / q ^ 7`. -/
theorem lem_main_gcd_density (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k t : ℕ} (hk : 17 ≤ k) (ht : 17 ≤ t) :
    1 - 1 / (Fintype.card F : ℝ) ^ 7 ≤
      ((goodPairSet F k t).card : ℝ) / ((Fintype.card F : ℝ) ^ (2 * k)) := by
  let q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := le_trans (by decide : 1 ≤ 2) hq2
  let m : ℕ := if k < t then 5 else k - t + 5
  have hm5 : 5 ≤ m := by dsimp only [m]; split_ifs <;> omega
  have hmk : m + 12 ≤ k := by dsimp only [m]; split_ifs <;> omega
  let D : Finset (F[X] × F[X]) := degreeLTFinset F k ×ˢ degreeLTFinset F k
  let Bad : Finset (F[X] × F[X]) := D \ goodPairSet F k t
  let Bad₀ : Finset (F[X] × F[X]) :=
    ({(0 : F[X])} ×ˢ degreeLTFinset F k) ∪ (degreeLTFinset F k ×ˢ {(0 : F[X])})
  let BadLow : Finset (F[X] × F[X]) := degreeLTFinset F (m + 1) ×ˢ degreeLTFinset F (m + 1)
  let S : Finset (ℕ × ℕ) := (Finset.range k ×ˢ Finset.range k).filter fun p ↦
    m < max p.1 p.2 ∧ max p.1 p.2 - m - 1 < min p.1 p.2
  let BadHigh : Finset (F[X] × F[X]) := S.biUnion fun p ↦
    (Polynomial.polysOfExactDegree F p.1 ×ˢ Polynomial.polysOfExactDegree F p.2) \
      Polynomial.gcdDegreeLePairs F p.1 p.2 (max p.1 p.2 - m - 1)
  have hcov : Bad ⊆ Bad₀ ∪ BadLow ∪ BadHigh := by
    rintro ⟨f, g⟩ hfg
    rw [Finset.mem_sdiff, Finset.mem_product, mem_degreeLTFinset, mem_degreeLTFinset,
      mem_goodPairSet, satisfiesGcdCond_iff] at hfg
    rcases hfg with ⟨⟨hfD, hgD⟩, hnot⟩
    by_cases hf0 : f = 0
    · subst hf0; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, mem_degreeLTFinset.mpr hgD⟩)))
    · by_cases hg0 : g = 0
      · subst hg0
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨mem_degreeLTFinset.mpr hfD, Finset.mem_singleton_self _⟩)))
      · have hfnat :=
          (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hfD)
        have hgnat :=
          (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hgD)
        by_cases hmax : max f.natDegree g.natDegree ≤ m
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rw [Finset.mem_product, mem_degreeLTFinset, mem_degreeLTFinset, Polynomial.mem_degreeLT,
            Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hf0,
            Polynomial.degree_eq_natDegree hg0]
          exact ⟨Nat.cast_lt.mpr (by omega), Nat.cast_lt.mpr (by omega)⟩
        · have hmax_gt : m < max f.natDegree g.natDegree := Nat.lt_of_not_le hmax
          have hgcd_ge : max f.natDegree g.natDegree ≤ (EuclideanDomain.gcd f g).natDegree + m :=
            not_lt.mp fun hlt ↦ hnot ⟨hfD, hgD, hlt⟩
          have hgcd_ub : (EuclideanDomain.gcd f g).natDegree ≤ min f.natDegree g.natDegree :=
            le_min (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left f g) hf0)
              (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right f g) hg0)
          refine Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨(f.natDegree, g.natDegree), ?_, ?_⟩)
          · rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
            exact ⟨⟨hfnat, hgnat⟩, hmax_gt, by omega⟩
          · rw [Finset.mem_sdiff, Finset.mem_product, Polynomial.mem_polysOfExactDegree,
              Polynomial.mem_polysOfExactDegree, Polynomial.mem_gcdDegreeLePairs]
            refine ⟨⟨⟨hf0, rfl⟩, ⟨hg0, rfl⟩⟩, fun hle ↦ ?_⟩
            dsimp only at hle; omega
  have hcardBad₀ : Bad₀.card ≤ 2 * q ^ k := by
    refine (Finset.card_union_le _ _).trans ?_
    simp only [Finset.card_product, Finset.card_singleton, one_mul, mul_one, card_degreeLTFinset]
    change q ^ k + q ^ k ≤ 2 * q ^ k; omega
  have hcardBadLow : BadLow.card ≤ q ^ (2 * m + 2) := by
    simp only [BadLow, Finset.card_product, card_degreeLTFinset, ← pow_add]
    rw [show (m + 1) + (m + 1) = 2 * m + 2 by omega]
  let Sdiag := (Finset.range k).image (fun v ↦ (v, v))
  let Sup := (Finset.Icc 1 m).biUnion fun d ↦ (Finset.range (k - d)).image (fun v ↦ (v, v + d))
  let Sdn := (Finset.Icc 1 m).biUnion fun d ↦ (Finset.range (k - d)).image (fun v ↦ (v + d, v))
  have hS_sub : S ⊆ Sdiag ∪ (Sup ∪ Sdn) := by
    rintro ⟨s, u⟩ hsu
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hsu
    rcases hsu with ⟨⟨hs, hu⟩, hmax, hj⟩
    rcases lt_trichotomy s u with hlt | rfl | hgt
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨u - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_image.mpr
          ⟨s, Finset.mem_range.mpr (by omega), Prod.ext rfl (by dsimp only; omega)⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨s - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_image.mpr
          ⟨u, Finset.mem_range.mpr (by omega), Prod.ext (by dsimp only; omega) rfl⟩⟩))
  let fTerm : ℕ × ℕ → ℕ := fun p ↦ (q - 1) ^ 2 * q ^ (min p.1 p.2 + m)
  have hcardBadHigh : BadHigh.card ≤ (q + 1) * q ^ (k + m) := by
    have h1 : BadHigh.card ≤ ∑ p ∈ S,
        ((Polynomial.polysOfExactDegree F p.1 ×ˢ Polynomial.polysOfExactDegree F p.2) \
          Polynomial.gcdDegreeLePairs F p.1 p.2 (max p.1 p.2 - m - 1)).card :=
      Finset.card_biUnion_le
    have h2 : ∑ p ∈ S,
          ((Polynomial.polysOfExactDegree F p.1 ×ˢ Polynomial.polysOfExactDegree F p.2) \
            Polynomial.gcdDegreeLePairs F p.1 p.2 (max p.1 p.2 - m - 1)).card =
        ∑ p ∈ S, fTerm p := Finset.sum_congr rfl fun p hp ↦ by
      rw [Finset.mem_filter] at hp; exact card_sdiff_gcdDegreeLePairs hp.2.1 hp.2.2
    have h3 : ∑ p ∈ S, fTerm p ≤ ∑ p ∈ Sdiag ∪ (Sup ∪ Sdn), fTerm p :=
      Finset.sum_le_sum_of_subset hS_sub
    have hdiag : ∑ p ∈ Sdiag, fTerm p ≤ (q - 1) * q ^ (k + m) := by
      rw [Finset.sum_image (fun _ _ _ _ hab ↦ congrArg Prod.fst hab)]
      refine (Finset.sum_congr rfl fun v _ ↦ by simp [fTerm]).trans_le (sum_tele_Ico q m k hq1)
    have hup : ∑ p ∈ Sup, fTerm p ≤ q ^ (k + m) := by
      refine (nat_sum_biUnion_le _ _ fTerm).trans
        ((Finset.sum_le_sum fun d _ ↦ ?_).trans (sum_tele_outer q k m hq1 (by omega)))
      rw [Finset.sum_image (fun _ _ _ _ hab ↦ congrArg Prod.fst hab)]
      exact (Finset.sum_congr rfl fun v _ ↦ by
        simp only [min_eq_left (Nat.le_add_right v d)]).trans_le (sum_tele_Ico q m (k - d) hq1)
    have hdn : ∑ p ∈ Sdn, fTerm p ≤ q ^ (k + m) := by
      refine (nat_sum_biUnion_le _ _ fTerm).trans
        ((Finset.sum_le_sum fun d _ ↦ ?_).trans (sum_tele_outer q k m hq1 (by omega)))
      rw [Finset.sum_image (fun _ _ _ _ hab ↦ congrArg Prod.snd hab)]
      exact (Finset.sum_congr rfl fun v _ ↦ by
        simp only [min_eq_right (Nat.le_add_right v d)]).trans_le (sum_tele_Ico q m (k - d) hq1)
    have hsum_le :
        (q - 1) * q ^ (k + m) + (q ^ (k + m) + q ^ (k + m)) ≤ (q + 1) * q ^ (k + m) := by
      zify [hq1]; ring_nf; linarith
    exact (h1.trans (h2.trans_le h3)).trans
      (((nat_sum_union_le Sdiag (Sup ∪ Sdn) fTerm).trans
        (Nat.add_le_add hdiag ((nat_sum_union_le Sup Sdn fTerm).trans
          (Nat.add_le_add hup hdn)))).trans hsum_le)
  have hbad_le : Bad.card ≤ 2 * q ^ k + q ^ (2 * m + 2) + (q + 1) * q ^ (k + m) :=
    (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hcardBad₀ hcardBadLow))
        hcardBadHigh))
  have hbad_mul : Bad.card * q ^ 7 ≤ q ^ (2 * k) := by
    have h0 : (2 * q ^ k + q ^ (2 * m + 2) + (q + 1) * q ^ (k + m)) * q ^ 7 =
        2 * q ^ (k + 7) + q ^ (2 * m + 9) + q ^ (k + m + 8) + q ^ (k + m + 7) := by
      rw [show q ^ (k + 7) = q ^ k * q ^ 7 from pow_add _ _ _,
        show q ^ (2 * m + 9) = q ^ (2 * m + 2) * q ^ 7 by
          rw [show 2 * m + 9 = 2 * m + 2 + 7 by omega, pow_add],
        show q ^ (k + m + 8) = q * (q ^ (k + m) * q ^ 7) by
          rw [← pow_add, ← pow_succ', show k + m + 7 + 1 = k + m + 8 by omega],
        show q ^ (k + m + 7) = q ^ (k + m) * q ^ 7 from pow_add _ _ _]
      ring
    have ht1 : 2 * q ^ (k + 7) ≤ q ^ (2 * k - 8) :=
      (Nat.mul_le_mul_right _ hq2).trans_eq (pow_succ' q (k + 7)).symm |>.trans
        (Nat.pow_le_pow_right hq1 (by omega))
    have ht2 : q ^ (2 * m + 9) ≤ q ^ (2 * k - 15) := Nat.pow_le_pow_right hq1 (by omega)
    have ht3 : q ^ (k + m + 8) ≤ q ^ (2 * k - 4) := Nat.pow_le_pow_right hq1 (by omega)
    have ht4 : q ^ (k + m + 7) ≤ q ^ (2 * k - 5) := Nat.pow_le_pow_right hq1 (by omega)
    have ht_sum : q ^ (2 * k - 8) + q ^ (2 * k - 15) + q ^ (2 * k - 4) + q ^ (2 * k - 5) ≤
        q ^ (2 * k) := by
      have ha : q ^ (2 * k - 15) ≤ q ^ (2 * k - 8) := Nat.pow_le_pow_right hq1 (by omega)
      have hb : q ^ (2 * k - 8) + q ^ (2 * k - 8) ≤ q ^ (2 * k - 7) := by
        rw [← two_mul, show 2 * k - 7 = 2 * k - 8 + 1 by omega, pow_succ']
        exact Nat.mul_le_mul_right _ hq2
      have hc : q ^ (2 * k - 7) ≤ q ^ (2 * k - 3) := Nat.pow_le_pow_right hq1 (by omega)
      have hd : q ^ (2 * k - 5) ≤ q ^ (2 * k - 4) := Nat.pow_le_pow_right hq1 (by omega)
      have he : q ^ (2 * k - 4) + q ^ (2 * k - 4) ≤ q ^ (2 * k - 3) := by
        rw [← two_mul, show 2 * k - 3 = 2 * k - 4 + 1 by omega, pow_succ']
        exact Nat.mul_le_mul_right _ hq2
      have hf : q ^ (2 * k - 3) + q ^ (2 * k - 3) ≤ q ^ (2 * k - 2) := by
        rw [← two_mul, show 2 * k - 2 = 2 * k - 3 + 1 by omega, pow_succ']
        exact Nat.mul_le_mul_right _ hq2
      have hg : q ^ (2 * k - 2) ≤ q ^ (2 * k) := Nat.pow_le_pow_right hq1 (by omega)
      omega
    exact ((Nat.mul_le_mul_right (q ^ 7) hbad_le).trans_eq h0).trans
      ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3) ht4).trans ht_sum)
  have hsubG : goodPairSet F k t ⊆ D := by
    rw [goodPairSet_def]; exact @Finset.filter_subset _ _ (Classical.decPred _) _
  have hsplit : (goodPairSet F k t).card + Bad.card = q ^ (2 * k) := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hsubG, Finset.card_product,
      card_degreeLTFinset, ← pow_add, two_mul]
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hsplitR : ((goodPairSet F k t).card : ℝ) + (Bad.card : ℝ) = (q : ℝ) ^ (2 * k) := by
    exact_mod_cast hsplit
  have hbadR : (Bad.card : ℝ) * (q : ℝ) ^ 7 ≤ (q : ℝ) ^ (2 * k) := by exact_mod_cast hbad_mul
  have hdiv : (Bad.card : ℝ) / (q : ℝ) ^ (2 * k) ≤ 1 / (q : ℝ) ^ 7 := by
    rw [div_le_div_iff₀ (pow_pos hqR _) (pow_pos hqR _), one_mul]; exact hbadR
  have hgoodR : ((goodPairSet F k t).card : ℝ) / (q : ℝ) ^ (2 * k) =
      1 - (Bad.card : ℝ) / (q : ℝ) ^ (2 * k) := by
    field_simp [hqR.ne']; linarith
  change 1 - 1 / (q : ℝ) ^ 7 ≤ ((goodPairSet F k t).card : ℝ) / (q : ℝ) ^ (2 * k)
  linarith

/-- **Subspace density transfer**: for `1 ≤ k`, `w : ℕ`, and
`E ≤ degreeLT F k` of dimension `k - 1`, density `1 - 1 / q ^ w` on `goodPairSet` implies density
`1 - 1 / q ^ ((w : ℤ) - 2)` on `goodPairSubspaceSet`. -/
theorem lem_subspace_density_transfer (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k t w : ℕ} (hk : 1 ≤ k) {E : Submodule F F[X]}
    (hE : E ≤ Polynomial.degreeLT F k) (hEdim : Module.finrank F E = k - 1)
    (hgood : 1 - 1 / (Fintype.card F : ℝ) ^ w ≤
      ((goodPairSet F k t).card : ℝ) / ((Fintype.card F : ℝ) ^ (2 * k))) :
    1 - 1 / (Fintype.card F : ℝ) ^ ((w : ℤ) - 2) ≤
      ((goodPairSubspaceSet F k t E).card : ℝ) / ((Fintype.card F : ℝ) ^ (2 * (k - 1))) := by
  let q : ℝ := Fintype.card F
  have hqpos : (0 : ℝ) < q := by dsimp only [q]; exact_mod_cast Fintype.card_pos
  have hunion_sub : (subspaceFinset F k E ×ˢ subspaceFinset F k E) ∪ goodPairSet F k t ⊆
      degreeLTFinset F k ×ˢ degreeLTFinset F k := Finset.union_subset
    (Finset.product_subset_product (subspaceFinset_subset_degreeLTFinset F k E)
      (subspaceFinset_subset_degreeLTFinset F k E))
    (by rw [goodPairSet_def]; exact @Finset.filter_subset _ _ (Classical.decPred _) _)
  have hinc := Finset.card_union_add_card_inter
    (subspaceFinset F k E ×ˢ subspaceFinset F k E) (goodPairSet F k t)
  rw [← goodPairSubspaceSet_eq_inter] at hinc
  have hcard_un : ((subspaceFinset F k E ×ˢ subspaceFinset F k E) ∪ goodPairSet F k t).card ≤
      (degreeLTFinset F k ×ˢ degreeLTFinset F k).card := Finset.card_le_card hunion_sub
  have hcardE2 : (subspaceFinset F k E ×ˢ subspaceFinset F k E).card =
      Fintype.card F ^ (2 * (k - 1)) := by
    rw [Finset.card_product, card_subspaceFinset hE, hEdim, ← pow_add, two_mul]
  have hcardD2 :
      (degreeLTFinset F k ×ˢ degreeLTFinset F k).card = Fintype.card F ^ (2 * k) := by
    rw [Finset.card_product, card_degreeLTFinset, ← pow_add, two_mul]
  rw [hcardE2] at hinc; rw [hcardD2] at hcard_un
  have hreal : q ^ (2 * (k - 1)) + ((goodPairSet F k t).card : ℝ) ≤
      q ^ (2 * k) + ((goodPairSubspaceSet F k t E).card : ℝ) := by
    dsimp only [q]
    exact_mod_cast (hinc.symm.trans_le (Nat.add_le_add_right hcard_un _))
  have hpow_rel : q ^ (2 * k) = q ^ 2 * q ^ (2 * (k - 1)) := by
    rw [← pow_add, show 2 + 2 * (k - 1) = 2 * k by omega]
  have hG_ge : q ^ (2 * k) * (1 - 1 / q ^ w) ≤ ((goodPairSet F k t).card : ℝ) := by
    rw [mul_comm]; exact (le_div_iff₀ (pow_pos hqpos (2 * k))).mp hgood
  have hw_pow : q ^ 2 / q ^ w = 1 / q ^ ((w : ℤ) - 2) := by
    rw [zpow_sub₀ hqpos.ne', zpow_natCast, zpow_two, ← sq, one_div_div]
  have hGE_ge : (1 - 1 / q ^ ((w : ℤ) - 2)) * q ^ (2 * (k - 1)) ≤
      ((goodPairSubspaceSet F k t E).card : ℝ) := by
    have hcalc : q ^ (2 * (k - 1)) * (1 - 1 / q ^ ((w : ℤ) - 2)) =
        q ^ (2 * (k - 1)) + q ^ (2 * k) * (1 - 1 / q ^ w) - q ^ (2 * k) := by
      rw [hpow_rel, show q ^ 2 * q ^ (2 * (k - 1)) * (1 - 1 / q ^ w) =
        q ^ 2 * q ^ (2 * (k - 1)) - q ^ (2 * (k - 1)) * (q ^ 2 / q ^ w) by ring, hw_pow]
      ring
    rw [mul_comm]; linarith
  exact (le_div_iff₀ (pow_pos hqpos _)).mpr hGE_ge

private lemma bad_pair_card_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k t : ℕ} (hk : 17 ≤ k) (ht : 17 ≤ t) {E : Submodule F F[X]}
    (hE : E ≤ Polynomial.degreeLT F k) (hEdim : Module.finrank F E = k - 1) :
    (((subspaceFinset F k E ×ˢ subspaceFinset F k E \
        goodPairSubspaceSet F k t E).card : ℕ) : ℝ) ≤
      (Fintype.card F : ℝ) ^ (2 * (k - 1)) / (Fintype.card F : ℝ) ^ 5 := by
  have h1 := lem_subspace_density_transfer F (w := 7) (by omega) hE hEdim
    (lem_main_gcd_density F hk ht)
  rw [show ((7 : ℕ) : ℤ) - 2 = (5 : ℕ) by decide, zpow_natCast] at h1
  have hsub : goodPairSubspaceSet F k t E ⊆ subspaceFinset F k E ×ˢ subspaceFinset F k E := by
    rw [goodPairSubspaceSet_def]; exact @Finset.filter_subset _ _ (Classical.decPred _) _
  have hcardE2 : (subspaceFinset F k E ×ˢ subspaceFinset F k E).card =
      Fintype.card F ^ (2 * (k - 1)) := by
    rw [Finset.card_product, card_subspaceFinset hE, hEdim, ← pow_add, two_mul]
  have hdiff : ((subspaceFinset F k E ×ˢ subspaceFinset F k E \
      goodPairSubspaceSet F k t E).card : ℝ) =
      (Fintype.card F : ℝ) ^ (2 * (k - 1)) - ((goodPairSubspaceSet F k t E).card : ℝ) := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), hcardE2]
    push_cast; rfl
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hGE : (Fintype.card F : ℝ) ^ (2 * (k - 1)) * (1 - 1 / (Fintype.card F : ℝ) ^ 5) ≤
      ((goodPairSubspaceSet F k t E).card : ℝ) := by
    rw [mul_comm]; exact (le_div_iff₀ (pow_pos hqpos _)).mp h1
  rw [hdiff]
  linarith [show (Fintype.card F : ℝ) ^ (2 * (k - 1)) -
    (Fintype.card F : ℝ) ^ (2 * (k - 1)) * (1 - 1 / (Fintype.card F : ℝ) ^ 5) =
    (Fintype.card F : ℝ) ^ (2 * (k - 1)) / (Fintype.card F : ℝ) ^ 5 by ring]

/-- **Main triple acceptance probability**: for `17 ≤ k`, `17 ≤ t`,
`E ≤ degreeLT F k` with `finrank F E = k - 1`, and `c ≠ 0` of degree `k - 1 + t`, the
probability that an accepted triple `(f₁, f₂, f₃) ∈ E³ ⊔ \Gamma` lies in `E³` is at least
`1 - 1 / q ^ 2`. -/
theorem thm_main_triple_prob (F : Type*) [Field F] [Fintype F]
    {k t : ℕ} (hk : 17 ≤ k) (ht : 17 ≤ t)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) :
    1 - 1 / (Fintype.card F : ℝ) ^ 2 ≤
      ((subspaceTripleSet F k E).card : ℝ) /
        (((subspaceTripleSet F k E).card + (badTripleSet F k E c).card : ℕ) : ℝ) := by
  classical
  let q : ℝ := Fintype.card F
  have hq2 : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast Fintype.one_lt_card
  have hqpos : (0 : ℝ) < q := by linarith
  have hE3 : (subspaceTripleSet F k E).card = Fintype.card F ^ (3 * (k - 1)) := by
    rw [card_subspaceTripleSet hE, hEdim]
  have hG_real : ((badTripleSet F k E c).card : ℝ) ≤
      (q ^ 3 - 1) * q ^ (k - 1) * (((subspaceFinset F k E ×ˢ subspaceFinset F k E \
        goodPairSubspaceSet F k t E).card : ℕ) : ℝ) := by
    have hqpow1 : 1 ≤ Fintype.card F ^ 3 := Nat.one_le_pow _ _ Fintype.card_pos
    have hr : ((badTripleSet F k E c).card : ℝ) ≤
        (((Fintype.card F ^ 3 - 1) * Fintype.card F ^ (k - 1) *
          ((subspaceFinset F k E ×ˢ subspaceFinset F k E \
            goodPairSubspaceSet F k t E).card) : ℕ) : ℝ) := by
      exact_mod_cast card_badTripleSet_le (by omega : 1 ≤ t) hE hEdim hc0 hcdeg
    push_cast [hqpow1] at hr; exact hr
  have hq3_nonneg : 0 ≤ (q ^ 3 - 1) * q ^ (k - 1) := by
    have : (1 : ℝ) ≤ q ^ 3 := one_le_pow₀ (by linarith); positivity
  have hG_bound : ((badTripleSet F k E c).card : ℝ) ≤
      ((q ^ 3 - 1) / q ^ 5) * ((subspaceTripleSet F k E).card : ℝ) := by
    refine hG_real.trans ((mul_le_mul_of_nonneg_left (bad_pair_card_le hk ht hE hEdim)
      hq3_nonneg).trans_eq ?_)
    rw [hE3]; push_cast
    rw [show 3 * (k - 1) = (k - 1) + 2 * (k - 1) by omega, pow_add]; ring
  have hmul_ineq : (q ^ 2 - 1) * ((badTripleSet F k E c).card : ℝ) ≤
      ((subspaceTripleSet F k E).card : ℝ) := by
    have hcoeff : (q ^ 2 - 1) * ((q ^ 3 - 1) / q ^ 5) ≤ 1 := by
      rw [mul_div_assoc', div_le_one (pow_pos hqpos 5)]; nlinarith [sq_nonneg q]
    calc (q ^ 2 - 1) * ((badTripleSet F k E c).card : ℝ)
      _ ≤ (q ^ 2 - 1) * (((q ^ 3 - 1) / q ^ 5) * ((subspaceTripleSet F k E).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hG_bound (by nlinarith)
      _ = ((q ^ 2 - 1) * ((q ^ 3 - 1) / q ^ 5)) * ((subspaceTripleSet F k E).card : ℝ) := by ring
      _ ≤ 1 * ((subspaceTripleSet F k E).card : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = ((subspaceTripleSet F k E).card : ℝ) := one_mul _
  have hden_pos : (0 : ℝ) < (((subspaceTripleSet F k E).card +
      (badTripleSet F k E c).card : ℕ) : ℝ) := by
    push_cast; rw [hE3]; exact_mod_cast add_pos_of_pos_of_nonneg (pow_pos Fintype.card_pos _)
      (Nat.zero_le _)
  rw [show (1 - 1 / q ^ 2 : ℝ) = (q ^ 2 - 1) / q ^ 2 by field_simp [hqpos.ne'],
    div_le_div_iff₀ (pow_pos hqpos 2) hden_pos]
  push_cast; linarith

/-- **Append polynomial probability (`\label{algorithm.polynomial prop}` / `Corollary`)**:
for `17 ≤ k`, `17 ≤ t`, `E ≤ degreeLT F k` with `finrank F E = k - 1`, and `c ≠ 0` of degree
`k - 1 + t`, `|E³| / (|E³| + |\Gamma_0|) ≥ 1 - 1 / q ^ 2`. -/
theorem cor_append_poly_prob (F : Type*) [Field F] [Fintype F]
    {k t : ℕ} (hk : 17 ≤ k) (ht : 17 ≤ t)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) :
    1 - 1 / (Fintype.card F : ℝ) ^ 2 ≤
      ((subspaceTripleSet F k E).card : ℝ) /
        (((subspaceTripleSet F k E).card + (badTripleFixTwoSet F k E c).card : ℕ) : ℝ) := by
  have hmain := thm_main_triple_prob F hk ht hE hEdim hc0 hcdeg
  have hden_le : (((subspaceTripleSet F k E).card +
      (badTripleFixTwoSet F k E c).card : ℕ) : ℝ) ≤
      (((subspaceTripleSet F k E).card + (badTripleSet F k E c).card : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_left (Finset.card_le_card (badTripleFixTwoSet_subset F k E c)) _
  have hE3 : (subspaceTripleSet F k E).card = Fintype.card F ^ (3 * (k - 1)) := by
    rw [card_subspaceTripleSet hE, hEdim]
  have hden_pos : (0 : ℝ) < (((subspaceTripleSet F k E).card +
      (badTripleFixTwoSet F k E c).card : ℕ) : ℝ) := by
    push_cast; rw [hE3]; exact_mod_cast add_pos_of_pos_of_nonneg (pow_pos Fintype.card_pos _)
      (Nat.zero_le _)
  exact hmain.trans (div_le_div_of_nonneg_left (by positivity) hden_pos hden_le)

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * x ≤ (1 - x) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_one_sub_pow hx0 hx1 n
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ (n + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
    have hquad : 1 - ((n + 1 : ℕ) : ℝ) * x ≤ (1 - (n : ℝ) * x) * (1 - x) := by
      push_cast; nlinarith [sq_nonneg x]
    exact hquad.trans hmul

/-- **Recovering `E` union bound**: over the independent-trial product
space `(E³ ⊔ \Gamma) × (Fin (k - 4) → (E³ ⊔ \Gamma_0))` modeling one initial accepted triple and
`k - 4` independent accepted append rounds (`k - 3` rounds total; see `README.md` for the fixed
initial-pair conditioning caveat in Remark `recoveringE` / Algorithm 1), all `k - 3` draws land
in `E³` with probability at least `(1 - 1 / q ^ 2) ^ (k - 3) ≥ 1 - (k - 3) / q ^ 2`. -/
theorem rem_recoveringE_union_bound (F : Type*) [Field F] [Fintype F]
    {k t : ℕ} (hk : 17 ≤ k) (ht : 17 ≤ t)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) :
    let Ω := { x // x ∈ acceptedInitialSet F k E c } ×
      (Fin (k - 4) → { x // x ∈ acceptedAppendSet F k E c })
    let goodEvent : Finset Ω := @Finset.filter _
      (fun ω : Ω ↦ ω.1.1 ∈ subspaceTripleSet F k E ∧
        ∀ i : Fin (k - 4), (ω.2 i).1 ∈ subspaceTripleSet F k E)
      (Classical.decPred _) Finset.univ
    (1 - ((k - 3 : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ 2 ≤
        (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ)) ∧
      ((1 - 1 / (Fintype.card F : ℝ) ^ 2) ^ (k - 3) ≤
        (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ)) := by
  intro Ω goodEvent
  let GoodProd := { x // x ∈ subspaceTripleSet F k E } ×
    (Fin (k - 4) → { x // x ∈ subspaceTripleSet F k E })
  have hbij : goodEvent.card = Fintype.card GoodProd := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun ω hω ↦
        (⟨ω.1.1, (@Finset.mem_filter _ _ (Classical.decPred _)).mp hω |>.2.1⟩,
         fun i ↦ ⟨(ω.2 i).1, (@Finset.mem_filter _ _ (Classical.decPred _)).mp hω |>.2.2 i⟩))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · rintro ⟨x₀, f⟩ _ ⟨y₀, g⟩ _ h
      exact Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1.1) h))
        (funext fun i ↦ Subtype.ext (congrArg (fun p ↦ (p.2 i).1) h))
    · rintro ⟨x₀, f⟩ _
      refine ⟨(⟨x₀.1, by
          rw [acceptedInitialSet_def]; exact Finset.mem_disjUnion.mpr (Or.inl x₀.2)⟩,
        fun i ↦ ⟨(f i).1, by
          rw [acceptedAppendSet_def]; exact Finset.mem_disjUnion.mpr (Or.inl (f i).2)⟩),
        (@Finset.mem_filter _ _ (Classical.decPred _)).mpr ⟨Finset.mem_univ _, x₀.2,
          fun i ↦ (f i).2⟩, by ext <;> rfl⟩
  have hratio : (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ) =
      (((subspaceTripleSet F k E).card : ℝ) /
        (((subspaceTripleSet F k E).card + (badTripleSet F k E c).card : ℕ) : ℝ)) *
      (((subspaceTripleSet F k E).card : ℝ) /
        (((subspaceTripleSet F k E).card + (badTripleFixTwoSet F k E c).card : ℕ) : ℝ)) ^
          (k - 4) := by
    rw [hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe,
      card_acceptedInitialSet, card_acceptedAppendSet]
    push_cast; rw [div_pow, mul_div_mul_comm]
  have hp₀ := thm_main_triple_prob F hk ht hE hEdim hc0 hcdeg
  have hp₁ := cor_append_poly_prob F hk ht hE hEdim hc0 hcdeg
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hinv_le : 1 / (Fintype.card F : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hbase_nonneg : 0 ≤ 1 - 1 / (Fintype.card F : ℝ) ^ 2 := by linarith
  have hprod_ge : (1 - 1 / (Fintype.card F : ℝ) ^ 2) ^ (k - 3) ≤
      (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ) := by
    rw [hratio, show k - 3 = 1 + (k - 4) by omega, pow_add, pow_one]
    exact mul_le_mul hp₀ (pow_le_pow_left₀ hbase_nonneg hp₁ (k - 4))
      (pow_nonneg hbase_nonneg _) (div_nonneg (by positivity) (by positivity))
  have hbern :=
    one_sub_mul_le_one_sub_pow (div_nonneg zero_le_one (by positivity)) hinv_le (k - 3)
  rw [mul_one_div] at hbern
  exact ⟨hbern.trans hprod_ge, hprod_ge⟩

/-- **Combined Theorem**: packages both conclusions of Theorem 4 for
`17 ≤ k`, `17 ≤ t`, `E ≤ degreeLT F k` of codimension `1`, and `c ≠ 0` of degree `k - 1 + t`:
(1) a single accepted triple lies in `E³` with probability `≥ 1 - 1 / q ^ 2`; and
(2) in the `(k - 3)`-round independent-trial model implied by `cor_append_poly_prob` and the union
bound (see `README.md` for the fixed-pair caveat in Remark `recoveringE`), all rounds land in `E³`
with probability `≥ (1 - 1 / q ^ 2) ^ (k - 3) ≥ 1 - (k - 3) / q ^ 2`. -/
theorem thm_main_star (F : Type*) [Field F] [Fintype F]
    {k t : ℕ} (hk : 17 ≤ k) (ht : 17 ≤ t)
    {E : Submodule F F[X]} (hE : E ≤ Polynomial.degreeLT F k)
    (hEdim : Module.finrank F E = k - 1) {c : F[X]} (hc0 : c ≠ 0)
    (hcdeg : c.natDegree = k - 1 + t) :
    let Ω := { x // x ∈ acceptedInitialSet F k E c } ×
      (Fin (k - 4) → { x // x ∈ acceptedAppendSet F k E c })
    let goodEvent : Finset Ω := @Finset.filter _
      (fun ω : Ω ↦ ω.1.1 ∈ subspaceTripleSet F k E ∧
        ∀ i : Fin (k - 4), (ω.2 i).1 ∈ subspaceTripleSet F k E)
      (Classical.decPred _) Finset.univ
    (1 - 1 / (Fintype.card F : ℝ) ^ 2 ≤
        ((subspaceTripleSet F k E).card : ℝ) /
          (((subspaceTripleSet F k E).card + (badTripleSet F k E c).card : ℕ) : ℝ)) ∧
      (1 - ((k - 3 : ℕ) : ℝ) / (Fintype.card F : ℝ) ^ 2 ≤
        (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ)) ∧
      ((1 - 1 / (Fintype.card F : ℝ) ^ 2) ^ (k - 3) ≤
        (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ)) :=
  ⟨thm_main_triple_prob F hk ht hE hEdim hc0 hcdeg,
    rem_recoveringE_union_bound F hk ht hE hEdim hc0 hcdeg⟩

end DensityAndRecovery

/-! ### Concrete joint non-vacuity witnesses over `ZMod 2` and `ZMod 5` -/

section ConcreteWitnesses

local instance instFactPrimeTwoCounting : Fact (Nat.Prime 2) := ⟨by decide⟩

local instance instFactPrimeFiveCounting : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Joint non-vacuity witness over `ZMod 2` (`k = 17, t = 17`, `E = monomialOmit (ZMod 2) 17 {0}`,
`c = X ^ 0 + X ^ 33`): all hypotheses of `thm_main_triple_prob` hold simultaneously, realizing the
single-twist TGRS subspace `tgrsPolySubspace ![0] ![17] ![1]` with acceptance probability
`≥ 3 / 4`. -/
theorem witness_zmod2_main_triple_prob :
    let E : Submodule (ZMod 2) (ZMod 2)[X] := Polynomial.monomialOmit (ZMod 2) 17 {0}
    let c : (ZMod 2)[X] := Polynomial.X ^ 0 + Polynomial.X ^ 33
    E ≤ Polynomial.degreeLT (ZMod 2) 17 ∧ Module.finrank (ZMod 2) E = 17 - 1 ∧
      c ≠ 0 ∧ c.natDegree = 17 - 1 + 17 ∧
      E ⊔ Submodule.span (ZMod 2) {c} =
        CodingTheory.tgrsPolySubspace (![(0 : Fin 17)] : Fin 1 → Fin 17) ![17] ![1] ∧
      (3 / 4 : ℝ) ≤ ((subspaceTripleSet (ZMod 2) 17 E).card : ℝ) /
        (((subspaceTripleSet (ZMod 2) 17 E).card +
          (badTripleSet (ZMod 2) 17 E c).card : ℕ) : ℝ) ∧
      (3 / 4 : ℝ) ≤ ((subspaceTripleSet (ZMod 2) 17 E).card : ℝ) /
        (((subspaceTripleSet (ZMod 2) 17 E).card +
          (badTripleFixTwoSet (ZMod 2) 17 E c).card : ℕ) : ℝ) := by
  intro E c
  have hE : E ≤ Polynomial.degreeLT (ZMod 2) 17 := Polynomial.monomialOmit_le_degreeLT 17 {0}
  have hEdim : Module.finrank (ZMod 2) E = 17 - 1 :=
    Polynomial.finrank_monomialOmit_singleton (by decide : 0 < 17)
  have hlt_deg : ((Polynomial.X : (ZMod 2)[X]) ^ 0).degree <
      ((Polynomial.X : (ZMod 2)[X]) ^ 33).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr (by decide)
  have hcdeg : c.natDegree = 17 - 1 + 17 := by
    dsimp only [c]; rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt_deg,
      Polynomial.natDegree_X_pow]
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have hc1 : (c.coeff 33 : ZMod 2) = 0 := by rw [h0, Polynomial.coeff_zero]
    simp [c, Polynomial.coeff_one] at hc1
  have htgrs : E ⊔ Submodule.span (ZMod 2) {c} =
      CodingTheory.tgrsPolySubspace (![(0 : Fin 17)] : Fin 1 → Fin 17) ![17] ![1] := by
    rw [tgrsPolySubspace_singleton_eq_monomialOmit_sup]; simp [E, c]
  have hmain := thm_main_triple_prob (ZMod 2) le_rfl le_rfl hE hEdim hc0 hcdeg
  have hcor := cor_append_poly_prob (ZMod 2) le_rfl le_rfl hE hEdim hc0 hcdeg
  have hnum : (3 / 4 : ℝ) = 1 - 1 / (Fintype.card (ZMod 2) : ℝ) ^ 2 := by
    rw [ZMod.card]; norm_num
  rw [← hnum] at hmain hcor
  exact ⟨hE, hEdim, hc0, hcdeg, htgrs, hmain, hcor⟩

/-- Joint positive union-bound witness over `ZMod 5` (`k = 17, t = 17`): all `14` rounds recover
elements of `E³` with probability at least `11 / 25 > 0`. -/
theorem witness_zmod5_recoveringE :
    let E : Submodule (ZMod 5) (ZMod 5)[X] := Polynomial.monomialOmit (ZMod 5) 17 {0}
    let c : (ZMod 5)[X] := Polynomial.X ^ 0 + Polynomial.X ^ 33
    let Ω := { x // x ∈ acceptedInitialSet (ZMod 5) 17 E c } ×
      (Fin (17 - 4) → { x // x ∈ acceptedAppendSet (ZMod 5) 17 E c })
    let goodEvent : Finset Ω := @Finset.filter _
      (fun ω : Ω ↦ ω.1.1 ∈ subspaceTripleSet (ZMod 5) 17 E ∧
        ∀ i : Fin (17 - 4), (ω.2 i).1 ∈ subspaceTripleSet (ZMod 5) 17 E)
      (Classical.decPred _) Finset.univ
    (11 / 25 : ℝ) ≤ (goodEvent.card : ℝ) / (Fintype.card Ω : ℝ) := by
  intro E c Ω goodEvent
  have hE : E ≤ Polynomial.degreeLT (ZMod 5) 17 := Polynomial.monomialOmit_le_degreeLT 17 {0}
  have hEdim : Module.finrank (ZMod 5) E = 17 - 1 :=
    Polynomial.finrank_monomialOmit_singleton (by decide : 0 < 17)
  have hlt_deg : ((Polynomial.X : (ZMod 5)[X]) ^ 0).degree <
      ((Polynomial.X : (ZMod 5)[X]) ^ 33).degree := by
    rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr (by decide)
  have hcdeg : c.natDegree = 17 - 1 + 17 := by
    dsimp only [c]; rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt_deg,
      Polynomial.natDegree_X_pow]
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have hc1 : (c.coeff 33 : ZMod 5) = 0 := by rw [h0, Polynomial.coeff_zero]
    simp [c, Polynomial.coeff_one] at hc1
  have hbound := (rem_recoveringE_union_bound (ZMod 5) le_rfl le_rfl hE hEdim hc0 hcdeg).1
  have hnum : (11 / 25 : ℝ) = 1 - ((17 - 3 : ℕ) : ℝ) / (Fintype.card (ZMod 5) : ℝ) ^ 2 := by
    rw [ZMod.card]; norm_num
  rw [← hnum] at hbound; exact hbound

end ConcreteWitnesses

end Papers.arxiv_2412_15160

end
