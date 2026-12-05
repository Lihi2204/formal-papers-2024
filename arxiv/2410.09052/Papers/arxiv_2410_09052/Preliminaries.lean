module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On $z$-ideals and
   $z$-closure operations of semirings, I", arXiv:2410.09052, https://arxiv.org/abs/2410.09052.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Jacobson.Ideal

/-!
# Preliminaries on Commutative Semirings and Their Ideals

This module formalizes the preliminary ideal-theoretic definitions and results for commutative
semirings needed in the study of $z$-ideals and $z$-closure operations: ideal product containment
in intersection, arithmetical semirings and their lattice-theoretic characterizations (including the
irreducible-implies-strongly-irreducible criterion), semiprime ideals and their elementwise
characterization, the prime-ideal intersection formula for the radical of an ideal, the Jacobson
radical of a commutative semiring (together with its identification with `Ring.jacobson` over
commutative rings), and semisimple commutative semirings.

## Main declarations

- `mul_le_inf`: for ideals $A, B$ of a commutative semiring $S$, $A * B \le A \sqcap B$.
- `IsArithmetical`, `isArithmetical_def`, `isArithmetical_iff`, `isArithmetical_iff_sup_inf`,
  `isArithmetical_of_distribLattice`,
  `isArithmetical_of_forall_irreducible_stronglyIrreducible`: arithmetical commutative semirings
  and equivalent lattice-distributivity and ideal-irreducibility criteria.
- `IsSemiprime`, `isSemiprime_def`, `isSemiprime_iff`, `isSemiprime_iff_forall_sq_mem`,
  `isPrime_isSemiprime`: semiprime ideals of a commutative semiring, their elementwise square
  characterization, and the implication from prime to semiprime ideals.
- `radical_eq_sInf_prime`: representation of the radical `I.radical` of an ideal $I$ as the
  infimum of all prime ideals containing $I$.
- `jacobsonRadical`, `jacobsonRadical_def`, `mem_jacobsonRadical_iff`,
  `jacobsonRadical_le_of_isMaximal`, `jacobsonRadical_eq_ring_jacobson`: the Jacobson radical
  of a commutative semiring and its coincidence with `Ring.jacobson` for commutative rings.
- `IsSemisimple`, `isSemisimple_def`, `isSemisimple_iff`,
  `isSemisimple_iff_forall_mem_isMaximal`: semisimple commutative semirings.

## Source correspondence

- Section `\label{prlm}` of Amartya Goswami, *"On $z$-ideals and $z$-closure operations of
  semirings, I"*, `arXiv:2410.09052`:
  - Lemma `\label{psi}`: `mul_le_inf`.
  - Arithmetic semirings: `IsArithmetical`, `isArithmetical_def`, `isArithmetical_iff`,
    `isArithmetical_iff_sup_inf`, `isArithmetical_of_distribLattice`,
    `isArithmetical_of_forall_irreducible_stronglyIrreducible`.
  - Equation `\label{rep}`: `radical_eq_sInf_prime`.
  - Semiprime ideals: `IsSemiprime`, `isSemiprime_def`, `isSemiprime_iff`,
    `isSemiprime_iff_forall_sq_mem`, `isPrime_isSemiprime`.
  - Jacobson radical and semisimple semirings: `jacobsonRadical`, `jacobsonRadical_def`,
    `mem_jacobsonRadical_iff`, `jacobsonRadical_le_of_isMaximal`,
    `jacobsonRadical_eq_ring_jacobson`, `IsSemisimple`, `isSemisimple_def`, `isSemisimple_iff`,
    `isSemisimple_iff_forall_mem_isMaximal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_09052

/-! ### 1. Ideal Products and Arithmetical Semirings -/

/-- For any two ideals $A$ and $B$ of a commutative semiring $S$, their product $A B$ is
contained in their intersection $A \cap B$. -/
theorem mul_le_inf {S : Type*} [CommSemiring S] (A B : Ideal S) : A * B ≤ A ⊓ B :=
  Ideal.mul_le_inf

/-- A commutative semiring $S$ is *arithmetical* if its ideal lattice $\mathrm{Id}(S)$ is
distributive, i.e., $A \cap (B + C) = (A \cap B) + (A \cap C)$ for all ideals
$A, B, C \in \mathrm{Id}(S)$. -/
def IsArithmetical (S : Type*) [CommSemiring S] : Prop :=
  ∀ A B C : Ideal S, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C)

/-- Definitional unfolding of `IsArithmetical`. -/
theorem isArithmetical_def (S : Type*) [CommSemiring S] :
    IsArithmetical S = ∀ A B C : Ideal S, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) :=
  rfl

/-- Characterization of `IsArithmetical S` via distributivity of `⊓` over `⊔` on `Ideal S`. -/
@[simp, grind =]
theorem isArithmetical_iff {S : Type*} [CommSemiring S] :
    IsArithmetical S ↔ ∀ A B C : Ideal S, A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) :=
  Iff.rfl

/-- A commutative semiring $S$ is arithmetical if and only if ideal addition distributes over
ideal intersection: $A + (B \cap C) = (A + B) \cap (A + C)$ for all $A, B, C \in \mathrm{Id}(S)$. -/
theorem isArithmetical_iff_sup_inf {S : Type*} [CommSemiring S] :
    IsArithmetical S ↔ ∀ A B C : Ideal S, A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C) := by
  refine ⟨fun h A B C => ?_, fun h A B C => ?_⟩
  · calc A ⊔ (B ⊓ C)
        = (A ⊔ (A ⊓ C)) ⊔ (B ⊓ C) := by rw [sup_inf_self]
      _ = A ⊔ ((C ⊓ A) ⊔ (C ⊓ B)) := by rw [sup_assoc, inf_comm A C, inf_comm B C]
      _ = A ⊔ (C ⊓ (A ⊔ B)) := by rw [← h C A B]
      _ = ((A ⊔ B) ⊓ A) ⊔ ((A ⊔ B) ⊓ C) := by
        rw [inf_comm (A ⊔ B) A, inf_sup_self, inf_comm C (A ⊔ B)]
      _ = (A ⊔ B) ⊓ (A ⊔ C) := by rw [← h (A ⊔ B) A C]
  · calc A ⊓ (B ⊔ C)
        = (A ⊓ (A ⊔ C)) ⊓ (B ⊔ C) := by rw [inf_sup_self]
      _ = A ⊓ ((C ⊔ A) ⊓ (C ⊔ B)) := by rw [inf_assoc, sup_comm A C, sup_comm B C]
      _ = A ⊓ (C ⊔ (A ⊓ B)) := by rw [← h C A B]
      _ = ((A ⊓ B) ⊔ A) ⊓ ((A ⊓ B) ⊔ C) := by
        rw [sup_comm (A ⊓ B) A, sup_inf_self, sup_comm C (A ⊓ B)]
      _ = (A ⊓ B) ⊔ (A ⊓ C) := by rw [← h (A ⊓ B) A C]

/-- If `Ideal S` carries an order-compatible `DistribLattice` structure, then $S$ is
arithmetical. -/
theorem isArithmetical_of_distribLattice {S : Type*} [CommSemiring S]
    [d : DistribLattice (Ideal S)]
    (hd : ∀ A B : Ideal S, @LE.le (Ideal S) d.toLE A B ↔ A ≤ B := by
      intros; rfl) :
    IsArithmetical S := by
  have hsup : ∀ A B : Ideal S,
      @Max.max (Ideal S) d.toSemilatticeSup.toMax A B = A ⊔ B := by
    intro A B
    apply le_antisymm
    · rw [← hd, @sup_le_iff (Ideal S) d.toSemilatticeSup, hd, hd]
      exact ⟨le_sup_left, le_sup_right⟩
    · rw [sup_le_iff, ← hd, ← hd]
      exact ⟨@le_sup_left (Ideal S) d.toSemilatticeSup A B,
        @le_sup_right (Ideal S) d.toSemilatticeSup A B⟩
  have hinf : ∀ A B : Ideal S,
      @Min.min (Ideal S) d.toSemilatticeInf.toMin A B = A ⊓ B := by
    intro A B
    apply le_antisymm
    · rw [le_inf_iff, ← hd, ← hd]
      exact ⟨@inf_le_left (Ideal S) d.toSemilatticeInf A B,
        @inf_le_right (Ideal S) d.toSemilatticeInf A B⟩
    · rw [← hd, @le_inf_iff (Ideal S) d.toSemilatticeInf, hd, hd]
      exact ⟨inf_le_left, inf_le_right⟩
  intro A B C
  have hdist := @inf_sup_left (Ideal S) d A B C
  rwa [hsup B C, hinf A (B ⊔ C), hinf A B, hinf A C, hsup (A ⊓ B) (A ⊓ C)] at hdist

/-- If every irreducible ideal $Q$ of a commutative semiring $S$ (meaning $U \cap V = Q \implies
U = Q \text{ or } V = Q$) is strongly irreducible (meaning $U \cap V \subseteq Q \implies
U \subseteq Q \text{ or } V \subseteq Q$), then $S$ is arithmetical. -/
theorem isArithmetical_of_forall_irreducible_stronglyIrreducible {S : Type*} [CommSemiring S]
    (h : ∀ Q : Ideal S,
      (∀ U V : Ideal S, U ⊓ V = Q → U = Q ∨ V = Q) →
      (∀ U V : Ideal S, U ⊓ V ≤ Q → U ≤ Q ∨ V ≤ Q)) :
    IsArithmetical S := by
  intro A B C
  refine le_antisymm ?_ le_inf_sup
  intro x hx
  by_contra hxJ
  set J : Ideal S := (A ⊓ B) ⊔ (A ⊓ C)
  let ℱ : Set (Ideal S) := { Q : Ideal S | J ≤ Q ∧ x ∉ Q }
  obtain ⟨Q, hJQ, hQmem, hQmax⟩ := zorn_le_nonempty₀ ℱ
    (fun c hc hcc y hyc =>
      ⟨sSup c,
        ⟨(hc hyc).1.trans (le_sSup hyc),
          fun hxSup =>
            let ⟨K, hKc, hxK⟩ := (Submodule.mem_sSup_of_directed ⟨y, hyc⟩ hcc.directedOn).1 hxSup
            (hc hKc).2 hxK⟩,
        fun _ => le_sSup⟩)
    J ⟨le_rfl, hxJ⟩
  have hQirr : ∀ U V : Ideal S, U ⊓ V = Q → U = Q ∨ V = Q := by
    intro U V hUV
    by_contra! hne
    have hxU : x ∈ U := by
      by_contra hxU
      have hQU : Q ≤ U := hUV ▸ inf_le_left
      exact hne.1 (le_antisymm (hQmax ⟨hJQ.trans hQU, hxU⟩ hQU) hQU)
    have hxV : x ∈ V := by
      by_contra hxV
      have hQV : Q ≤ V := hUV ▸ inf_le_right
      exact hne.2 (le_antisymm (hQmax ⟨hJQ.trans hQV, hxV⟩ hQV) hQV)
    exact hQmem.2 (hUV ▸ ⟨hxU, hxV⟩)
  have hQstr := h Q hQirr
  have hABQ : A ≤ Q ∨ B ≤ Q := hQstr A B (le_trans le_sup_left hJQ)
  have hACQ : A ≤ Q ∨ C ≤ Q := hQstr A C (le_trans le_sup_right hJQ)
  rcases hABQ with hAQ | hBQ
  · exact hQmem.2 (hAQ hx.1)
  · rcases hACQ with hAQ | hCQ
    · exact hQmem.2 (hAQ hx.1)
    · exact hQmem.2 ((sup_le hBQ hCQ) hx.2)

/-! ### 2. Semiprime Ideals and Prime Radical Representation -/

/-- A proper ideal $Q$ of a commutative semiring $S$ is *semiprime* if $A^2 \subseteq Q$
implies $A \subseteq Q$ for every ideal $A \in \mathrm{Id}(S)$. -/
def IsSemiprime {S : Type*} [CommSemiring S] (Q : Ideal S) : Prop :=
  Q ≠ ⊤ ∧ ∀ ⦃A : Ideal S⦄, A ^ 2 ≤ Q → A ≤ Q

/-- Definitional unfolding of `IsSemiprime`. -/
theorem isSemiprime_def {S : Type*} [CommSemiring S] (Q : Ideal S) :
    IsSemiprime Q = (Q ≠ ⊤ ∧ ∀ ⦃A : Ideal S⦄, A ^ 2 ≤ Q → A ≤ Q) :=
  rfl

/-- Characterization of `IsSemiprime Q` in terms of squares of ideals. -/
@[simp, grind =]
theorem isSemiprime_iff {S : Type*} [CommSemiring S] {Q : Ideal S} :
    IsSemiprime Q ↔ Q ≠ ⊤ ∧ ∀ ⦃A : Ideal S⦄, A ^ 2 ≤ Q → A ≤ Q :=
  Iff.rfl

/-- Elementwise characterization of `IsSemiprime`: a proper ideal $Q$ of a commutative semiring
$S$ is semiprime if and only if $x^2 \in Q$ implies $x \in Q$ for all $x \in S$. -/
theorem isSemiprime_iff_forall_sq_mem {S : Type*} [CommSemiring S] {Q : Ideal S} :
    IsSemiprime Q ↔ Q ≠ ⊤ ∧ ∀ x : S, x ^ 2 ∈ Q → x ∈ Q := by
  refine ⟨fun ⟨hTop, hA⟩ => ⟨hTop, fun x hx => ?_⟩, fun ⟨hTop, hx⟩ => ⟨hTop, fun A hA a ha => ?_⟩⟩
  · have hspan : Ideal.span {x} ^ 2 ≤ Q := by
      rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
      exact hx
    exact hA hspan (Ideal.subset_span rfl)
  · apply hx a
    rw [sq]
    exact hA (sq A ▸ Ideal.mul_mem_mul ha ha)

/-- Every prime ideal of a commutative semiring is semiprime. -/
theorem isPrime_isSemiprime {S : Type*} [CommSemiring S] {P : Ideal S}
    (hP : P.IsPrime) : IsSemiprime P := by
  refine ⟨hP.ne_top, fun A hA => ?_⟩
  rw [sq] at hA
  exact (hP.mul_le.mp hA).elim id id

/-- For any ideal $I$ of a commutative semiring $S$, its radical $\sqrt{I}$ equals the
intersection of all prime ideals of $S$ containing $I$. -/
theorem radical_eq_sInf_prime {S : Type*} [CommSemiring S] (I : Ideal S) :
    I.radical = sInf { P : Ideal S | P.IsPrime ∧ I ≤ P } := by
  rw [Ideal.radical_eq_sInf]
  congr 1
  ext P
  exact and_comm

/-! ### 3. Jacobson Radical and Semisimple Semirings -/

/-- The *Jacobson radical* $\mathcal{J}(S)$ of a commutative semiring $S$ is the intersection
of all maximal ideals of $S$. -/
def jacobsonRadical (S : Type*) [CommSemiring S] : Ideal S :=
  sInf { M : Ideal S | M.IsMaximal }

/-- Definitional unfolding of `jacobsonRadical`. -/
theorem jacobsonRadical_def (S : Type*) [CommSemiring S] :
    jacobsonRadical S = sInf { M : Ideal S | M.IsMaximal } :=
  rfl

/-- An element $x \in S$ belongs to `jacobsonRadical S` if and only if $x$ lies in every
maximal ideal of $S$. -/
@[simp, grind =]
theorem mem_jacobsonRadical_iff {S : Type*} [CommSemiring S] {x : S} :
    x ∈ jacobsonRadical S ↔ ∀ ⦃M : Ideal S⦄, M.IsMaximal → x ∈ M := by
  rw [jacobsonRadical_def, Ideal.mem_sInf]
  rfl

/-- The Jacobson radical of $S$ is contained in every maximal ideal $M$ of $S$. -/
theorem jacobsonRadical_le_of_isMaximal {S : Type*} [CommSemiring S] {M : Ideal S}
    (hM : M.IsMaximal) : jacobsonRadical S ≤ M :=
  sInf_le hM

/-- Over any commutative ring $R$, `jacobsonRadical R` coincides with Mathlib's
`Ring.jacobson R`. -/
theorem jacobsonRadical_eq_ring_jacobson (R : Type*) [CommRing R] :
    jacobsonRadical R = Ring.jacobson R := by
  rw [jacobsonRadical_def, Ring.jacobson, Module.jacobson]
  simp_rw [Ideal.isMaximal_def]

/-- A commutative semiring $S$ is *semisimple* if its Jacobson radical vanishes:
$\mathcal{J}(S) = 0$. -/
def IsSemisimple (S : Type*) [CommSemiring S] : Prop :=
  jacobsonRadical S = ⊥

/-- Definitional unfolding of `IsSemisimple`. -/
theorem isSemisimple_def (S : Type*) [CommSemiring S] :
    IsSemisimple S = (jacobsonRadical S = ⊥) :=
  rfl

/-- Characterization of `IsSemisimple S` via vanishing of `jacobsonRadical S`. -/
@[simp, grind =]
theorem isSemisimple_iff {S : Type*} [CommSemiring S] :
    IsSemisimple S ↔ jacobsonRadical S = ⊥ :=
  Iff.rfl

/-- A commutative semiring $S$ is semisimple if and only if $0$ is the only element belonging to
every maximal ideal of $S$. -/
theorem isSemisimple_iff_forall_mem_isMaximal {S : Type*} [CommSemiring S] :
    IsSemisimple S ↔ ∀ x : S, (∀ ⦃M : Ideal S⦄, M.IsMaximal → x ∈ M) → x = 0 := by
  rw [isSemisimple_iff, Submodule.eq_bot_iff]
  simp only [mem_jacobsonRadical_iff]

end Papers.arxiv_2410_09052
