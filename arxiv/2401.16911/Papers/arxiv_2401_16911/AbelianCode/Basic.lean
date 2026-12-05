module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2401_16911.AbelianCode.Cyclic
public import PaperLib.InformationTheory.Coding.GroupAlgebraCode

/-!
# Two-Dimensional $q$-Orbits, Abelian Codes, and Defining Sets

Formalization of the two-dimensional abelian code framework in Section II (`\label{preliminaries}`)
of José Joaquín Bernal, *"Generalized Reed-Muller codes: A new construction of information sets"*
(`arXiv:2401.16911v1`): two-dimensional $q$-orbits (`qOrbit`), $q$-orbit closure (`IsQOrbitClosed`),
bivariate evaluation `evalAbelianWord`, defining sets `abelianDefiningSet`, abelian codes
`abelianCodeOfDefiningSet`, the bivariate quotient algebra isomorphism `abelianAlgebraEquiv` via
`InformationTheory.bivariateQuotAlgEquiv` and `InformationTheory.groupAlgebraEquivFun`, and ideal
correspondence `abelianCodeIdealOfDefiningSet`.

## Main declarations

* `Papers.«arxiv-2401.16911».qOrbit`, `Papers.«arxiv-2401.16911».IsQOrbitClosed`,
  `Papers.«arxiv-2401.16911».image_fst_qOrbit`, `Papers.«arxiv-2401.16911».image_snd_qOrbit`.
* `Papers.«arxiv-2401.16911».evalAbelianWord`, `Papers.«arxiv-2401.16911».abelianDefiningSet`,
  `Papers.«arxiv-2401.16911».abelianCodeOfDefiningSet`,
  `Papers.«arxiv-2401.16911».abelianAlgebraEquiv`,
  `Papers.«arxiv-2401.16911».abelianCodeIdealOfDefiningSet`,
  `Papers.«arxiv-2401.16911».mul_mem_abelianDefiningSet`,
  `Papers.«arxiv-2401.16911».isQOrbitClosed_abelianDefiningSet`.

## Source correspondence

* `main.tex`: `\label{preliminaries}` (lines 127–164),
  Definition 1 (`\label{definingset}`, lines 135–141), Definition 3 (lines 151–154),
  Definition 4 (`\label{qorbita}`, lines 158–161).
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

/-! ### 1. Two-dimensional $q$-orbits and closure -/

section QOrbitSection

variable {q r₁ r₂ : ℕ}

private lemma exists_iterate_lt_card_eq {α : Type*} [Fintype α] (f : α → α) (x : α) (i : ℕ) :
    ∃ j < Fintype.card α, (f^[j]) x = (f^[i]) x := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < Fintype.card α
    · exact ⟨i, hi, rfl⟩
    · have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
      obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun k : Fin (Fintype.card α + 1) ↦ (f^[k.1]) x) hlt
      wlog hle : u.1 < v.1 generalizing u v
      · exact this v u huv.symm heq.symm
          (Nat.lt_of_le_of_ne (not_lt.mp hle) (Fin.val_ne_iff.mpr huv.symm))
      have hv_le : v.1 ≤ i := by omega
      have hrew : (f^[i]) x = (f^[i - v.1 + u.1]) x := by
        have hi_eq : i = (i - v.1) + v.1 := (Nat.sub_add_cancel hv_le).symm
        conv_lhs => rw [hi_eq]
        rw [Function.iterate_add_apply, heq.symm, ← Function.iterate_add_apply]
      rw [hrew]
      exact ih (i - v.1 + u.1) (by omega)

/-- The $q$-orbit of $(a_1, a_2) \in \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ modulo
$(r_1, r_2)$: $\{(a_1 q^i, a_2 q^i) \mid 0 \le i < r_1 r_2\}$. -/
def qOrbit (q r₁ r₂ : ℕ) (a : ZMod r₁ × ZMod r₂) : Finset (ZMod r₁ × ZMod r₂) :=
  (Finset.range (r₁ * r₂)).image (fun i ↦ (a.1 * (q : ZMod r₁) ^ i, a.2 * (q : ZMod r₂) ^ i))

/-- Defining equation for `qOrbit`. -/
theorem qOrbit_def (q r₁ r₂ : ℕ) (a : ZMod r₁ × ZMod r₂) :
    qOrbit q r₁ r₂ a =
      (Finset.range (r₁ * r₂)).image
        (fun i ↦ (a.1 * (q : ZMod r₁) ^ i, a.2 * (q : ZMod r₂) ^ i)) := by
  rw [qOrbit]

private lemma iterate_prod_mul_cast_pow (q : ℕ) (a : ZMod r₁ × ZMod r₂) (i : ℕ) :
    ((fun x : ZMod r₁ × ZMod r₂ ↦ (x.1 * (q : ZMod r₁), x.2 * (q : ZMod r₂)))^[i]) a =
      (a.1 * (q : ZMod r₁) ^ i, a.2 * (q : ZMod r₂) ^ i) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih]; ext <;> simp [pow_succ, mul_assoc]

@[simp, grind =]
theorem mem_qOrbit_iff [NeZero r₁] [NeZero r₂] {a b : ZMod r₁ × ZMod r₂} :
    b ∈ qOrbit q r₁ r₂ a ↔
      ∃ i : ℕ, (a.1 * (q : ZMod r₁) ^ i, a.2 * (q : ZMod r₂) ^ i) = b := by
  rw [qOrbit, Finset.mem_image]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  obtain ⟨j, hj, heq⟩ := exists_iterate_lt_card_eq
    (fun x : ZMod r₁ × ZMod r₂ ↦ (x.1 * (q : ZMod r₁), x.2 * (q : ZMod r₂))) a i
  rw [Fintype.card_prod, ZMod.card, ZMod.card] at hj
  rw [iterate_prod_mul_cast_pow, iterate_prod_mul_cast_pow] at heq
  exact ⟨j, Finset.mem_range.mpr hj, heq.trans hi⟩

/-- Every pair belongs to its own $q$-orbit. -/
theorem self_mem_qOrbit [NeZero r₁] [NeZero r₂] (a : ZMod r₁ × ZMod r₂) :
    a ∈ qOrbit q r₁ r₂ a :=
  mem_qOrbit_iff.mpr ⟨0, by simp⟩

/-- Every $q$-orbit is nonempty. -/
theorem qOrbit_nonempty [NeZero r₁] [NeZero r₂] (a : ZMod r₁ × ZMod r₂) :
    (qOrbit q r₁ r₂ a).Nonempty :=
  ⟨a, self_mem_qOrbit a⟩

/-- Multiplying both coordinates of an element in `qOrbit q r₁ r₂ a` by $q$ stays in the
orbit. -/
theorem mul_cast_mem_qOrbit [NeZero r₁] [NeZero r₂] {a b : ZMod r₁ × ZMod r₂}
    (hb : b ∈ qOrbit q r₁ r₂ a) :
    (b.1 * (q : ZMod r₁), b.2 * (q : ZMod r₂)) ∈ qOrbit q r₁ r₂ a := by
  obtain ⟨i, rfl⟩ := mem_qOrbit_iff.mp hb
  exact mem_qOrbit_iff.mpr ⟨i + 1, by ext <;> simp [pow_succ, mul_assoc]⟩

/-- When $\gcd(q, r_1) = \gcd(q, r_2) = 1$, membership in $q$-orbits is symmetric. -/
theorem mem_qOrbit_comm [NeZero r₁] [NeZero r₂] (hq₁ : Nat.Coprime q r₁) (hq₂ : Nat.Coprime q r₂)
    {a b : ZMod r₁ × ZMod r₂} :
    b ∈ qOrbit q r₁ r₂ a ↔ a ∈ qOrbit q r₁ r₂ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> {
    obtain ⟨i, rfl⟩ := mem_qOrbit_iff.mp h
    obtain ⟨j, hj₁, hj₂⟩ := exists_joint_pow_mul_eq_one_of_coprime hq₁ hq₂ i
    exact mem_qOrbit_iff.mpr ⟨j, Prod.ext (by dsimp; rw [mul_assoc, hj₁, mul_one])
      (by dsimp; rw [mul_assoc, hj₂, mul_one])⟩ }

/-- When $\gcd(q, r_1) = \gcd(q, r_2) = 1$, $b \in Q_q(a)$ if and only if
$Q_q(a) = Q_q(b)$. -/
theorem mem_qOrbit_iff_qOrbit_eq [NeZero r₁] [NeZero r₂] (hq₁ : Nat.Coprime q r₁)
    (hq₂ : Nat.Coprime q r₂) {a b : ZMod r₁ × ZMod r₂} :
    b ∈ qOrbit q r₁ r₂ a ↔ qOrbit q r₁ r₂ a = qOrbit q r₁ r₂ b := by
  refine ⟨fun h ↦ Finset.ext fun c ↦ ?_, fun h ↦ h ▸ self_mem_qOrbit b⟩
  obtain ⟨i, rfl⟩ := mem_qOrbit_iff.mp h
  obtain ⟨j, hj₁, hj₂⟩ := exists_joint_pow_mul_eq_one_of_coprime hq₁ hq₂ i
  simp only [mem_qOrbit_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨j + k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨i + k, ?_⟩⟩
  · rw [← hk]; exact Prod.ext (by dsimp; rw [pow_add, ← mul_assoc, mul_assoc a.1, hj₁, mul_one])
      (by dsimp; rw [pow_add, ← mul_assoc, mul_assoc a.2, hj₂, mul_one])
  · rw [← hk]
    exact Prod.ext (by dsimp; rw [pow_add, mul_assoc]) (by dsimp; rw [pow_add, mul_assoc])

/-- When $\gcd(q, r_1) = \gcd(q, r_2) = 1$, distinct $q$-orbits are disjoint. -/
theorem disjoint_qOrbit_of_notMem [NeZero r₁] [NeZero r₂] (hq₁ : Nat.Coprime q r₁)
    (hq₂ : Nat.Coprime q r₂) {a b : ZMod r₁ × ZMod r₂} (h : b ∉ qOrbit q r₁ r₂ a) :
    Disjoint (qOrbit q r₁ r₂ a) (qOrbit q r₁ r₂ b) := by
  rw [Finset.disjoint_left]
  intro c hca hcb
  apply h
  rw [mem_qOrbit_iff_qOrbit_eq hq₁ hq₂] at hca hcb ⊢
  exact hca.trans hcb.symm

/-- Projecting a $q$-orbit onto the first coordinate yields `ZMod.cyclotomicCoset r₁ q a.1`. -/
@[simp]
theorem image_fst_qOrbit [NeZero r₁] [NeZero r₂] (a : ZMod r₁ × ZMod r₂) :
    (qOrbit q r₁ r₂ a).image Prod.fst = ZMod.cyclotomicCoset r₁ q a.1 := by
  ext x
  simp only [Finset.mem_image, mem_qOrbit_iff, ZMod.mem_cyclotomicCoset]
  exact ⟨fun ⟨_, ⟨i, hi⟩, hyx⟩ ↦ ⟨i, by rw [← hyx, ← hi]⟩,
    fun ⟨i, hi⟩ ↦ ⟨(a.1 * (q : ZMod r₁) ^ i, a.2 * (q : ZMod r₂) ^ i), ⟨i, rfl⟩, hi.symm⟩⟩

/-- Projecting a $q$-orbit onto the second coordinate yields `ZMod.cyclotomicCoset r₂ q a.2`. -/
@[simp]
theorem image_snd_qOrbit [NeZero r₁] [NeZero r₂] (a : ZMod r₁ × ZMod r₂) :
    (qOrbit q r₁ r₂ a).image Prod.snd = ZMod.cyclotomicCoset r₂ q a.2 := by
  ext x
  simp only [Finset.mem_image, mem_qOrbit_iff, ZMod.mem_cyclotomicCoset]
  exact ⟨fun ⟨_, ⟨i, hi⟩, hyx⟩ ↦ ⟨i, by rw [← hyx, ← hi]⟩,
    fun ⟨i, hi⟩ ↦ ⟨(a.1 * (q : ZMod r₁) ^ i, a.2 * (q : ZMod r₂) ^ i), ⟨i, rfl⟩, hi.symm⟩⟩

/-- A subset $D \subseteq \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ is closed under $q$-orbits
if $(a_1 q, a_2 q) \in D$ for all $(a_1, a_2) \in D$. -/
def IsQOrbitClosed (q r₁ r₂ : ℕ) (D : Finset (ZMod r₁ × ZMod r₂)) : Prop :=
  ∀ a ∈ D, (a.1 * (q : ZMod r₁), a.2 * (q : ZMod r₂)) ∈ D

/-- Defining equation for `IsQOrbitClosed`. -/
theorem isQOrbitClosed_def (q r₁ r₂ : ℕ) (D : Finset (ZMod r₁ × ZMod r₂)) :
    IsQOrbitClosed q r₁ r₂ D ↔ ∀ a ∈ D, (a.1 * (q : ZMod r₁), a.2 * (q : ZMod r₂)) ∈ D :=
  Iff.rfl

@[simp, grind =]
theorem isQOrbitClosed_iff {D : Finset (ZMod r₁ × ZMod r₂)} :
    IsQOrbitClosed q r₁ r₂ D ↔ ∀ a ∈ D, (a.1 * (q : ZMod r₁), a.2 * (q : ZMod r₂)) ∈ D :=
  Iff.rfl

/-- A subset $D \subseteq \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ is closed under $q$-orbits
if and only if it contains the $q$-orbit of every $a \in D$. -/
theorem isQOrbitClosed_iff_qOrbit_subset [NeZero r₁] [NeZero r₂]
    {D : Finset (ZMod r₁ × ZMod r₂)} :
    IsQOrbitClosed q r₁ r₂ D ↔ ∀ a ∈ D, qOrbit q r₁ r₂ a ⊆ D := by
  refine ⟨fun h a ha b hb ↦ ?_, fun h a ha ↦ h a ha (mul_cast_mem_qOrbit (self_mem_qOrbit a))⟩
  obtain ⟨i, rfl⟩ := mem_qOrbit_iff.mp hb
  clear hb
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    simpa [pow_succ, mul_assoc] using h (a.1 * (q : ZMod r₁) ^ i, a.2 * (q : ZMod r₂) ^ i) ih

/-- When $\gcd(q, r_1) = \gcd(q, r_2) = 1$, the complement of a $q$-orbit-closed set is
also closed under $q$-orbits. -/
theorem IsQOrbitClosed.compl [NeZero r₁] [NeZero r₂] (hq₁ : Nat.Coprime q r₁)
    (hq₂ : Nat.Coprime q r₂) {D : Finset (ZMod r₁ × ZMod r₂)} (hD : IsQOrbitClosed q r₁ r₂ D) :
    IsQOrbitClosed q r₁ r₂ Dᶜ := by
  intro a ha
  rw [Finset.mem_compl] at ha ⊢
  intro hmem
  apply ha
  exact isQOrbitClosed_iff_qOrbit_subset.mp hD _ hmem
    ((mem_qOrbit_comm hq₁ hq₂).mp (mul_cast_mem_qOrbit (self_mem_qOrbit a)))

end QOrbitSection

/-! ### 2. Two-dimensional abelian codes, bivariate quotient algebra, and defining sets -/

section AbelianCodes

variable {F E : Type*} {q r₁ r₂ : ℕ}

/-- Bivariate polynomial evaluation of a 2D abelian word
$P : \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2} \to F$ at $(\zeta_1, \zeta_2) \in E^2$:
$\sum_{(i_1, i_2)} P(i_1, i_2) \zeta_1^{i_1} \zeta_2^{i_2}$. -/
def evalAbelianWord [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero r₁] [NeZero r₂]
    (ζ₁ ζ₂ : E) (P : ZMod r₁ × ZMod r₂ → F) : E :=
  ∑ i : ZMod r₁ × ZMod r₂, algebraMap F E (P i) * ζ₁ ^ i.1.val * ζ₂ ^ i.2.val

/-- Defining equation for `evalAbelianWord`. -/
theorem evalAbelianWord_def [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero r₁] [NeZero r₂]
    (ζ₁ ζ₂ : E) (P : ZMod r₁ × ZMod r₂ → F) :
    evalAbelianWord ζ₁ ζ₂ P =
      ∑ i : ZMod r₁ × ZMod r₂, algebraMap F E (P i) * ζ₁ ^ i.1.val * ζ₂ ^ i.2.val := by
  rw [evalAbelianWord]

@[simp]
theorem evalAbelianWord_zero [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero r₁]
    [NeZero r₂] (ζ₁ ζ₂ : E) :
    evalAbelianWord ζ₁ ζ₂ (0 : ZMod r₁ × ZMod r₂ → F) = 0 := by
  simp [evalAbelianWord]

@[simp]
theorem evalAbelianWord_add [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero r₁]
    [NeZero r₂] (ζ₁ ζ₂ : E) (P₁ P₂ : ZMod r₁ × ZMod r₂ → F) :
    evalAbelianWord ζ₁ ζ₂ (P₁ + P₂) =
      evalAbelianWord ζ₁ ζ₂ P₁ + evalAbelianWord ζ₁ ζ₂ P₂ := by
  simp only [evalAbelianWord, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

@[simp]
theorem evalAbelianWord_smul [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero r₁]
    [NeZero r₂] (ζ₁ ζ₂ : E) (a : F) (P : ZMod r₁ × ZMod r₂ → F) :
    evalAbelianWord ζ₁ ζ₂ (a • P) = algebraMap F E a * evalAbelianWord ζ₁ ζ₂ P := by
  simp only [evalAbelianWord, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]

/-- The defining set of a two-dimensional abelian code
$C \subseteq F^{\mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}}$ with respect to
$(\alpha_1, \alpha_2) \in E^2$:
$D_\alpha(C) = \{(a_1, a_2) \in \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2} \mid
\forall P \in C, P(\alpha_1^{a_1}, \alpha_2^{a_2}) = 0\}$. -/
def abelianDefiningSet [Field F] [Field E] [Algebra F E] [NeZero r₁] [NeZero r₂]
    (α₁ α₂ : E) (C : TauCeti.LinearCode F (ZMod r₁ × ZMod r₂)) : Set (ZMod r₁ × ZMod r₂) :=
  {a : ZMod r₁ × ZMod r₂ | ∀ P ∈ C, evalAbelianWord (α₁ ^ a.1.val) (α₂ ^ a.2.val) P = 0}

/-- Defining equation for `abelianDefiningSet`. -/
theorem abelianDefiningSet_def [Field F] [Field E] [Algebra F E] [NeZero r₁] [NeZero r₂]
    (α₁ α₂ : E) (C : TauCeti.LinearCode F (ZMod r₁ × ZMod r₂)) :
    abelianDefiningSet α₁ α₂ C =
      {a : ZMod r₁ × ZMod r₂ | ∀ P ∈ C, evalAbelianWord (α₁ ^ a.1.val) (α₂ ^ a.2.val) P = 0} := by
  rw [abelianDefiningSet]

@[simp, grind =]
theorem mem_abelianDefiningSet_iff [Field F] [Field E] [Algebra F E] [NeZero r₁] [NeZero r₂]
    {α₁ α₂ : E} {C : TauCeti.LinearCode F (ZMod r₁ × ZMod r₂)} {a : ZMod r₁ × ZMod r₂} :
    a ∈ abelianDefiningSet α₁ α₂ C ↔
      ∀ P ∈ C, evalAbelianWord (α₁ ^ a.1.val) (α₂ ^ a.2.val) P = 0 :=
  Iff.rfl

/-- The two-dimensional abelian code over $F$ determined by a defining set
$D \subseteq \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ with respect to $(\alpha_1, \alpha_2)$:
$\{P : \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2} \to F \mid
\forall (a_1, a_2) \in D, P(\alpha_1^{a_1}, \alpha_2^{a_2}) = 0\}$. -/
def abelianCodeOfDefiningSet (F : Type*) [Field F] [Field E] [Algebra F E] [NeZero r₁] [NeZero r₂]
    (α₁ α₂ : E) (D : Finset (ZMod r₁ × ZMod r₂)) : TauCeti.LinearCode F (ZMod r₁ × ZMod r₂) where
  carrier := {P : ZMod r₁ × ZMod r₂ → F |
    ∀ a ∈ D, evalAbelianWord (α₁ ^ a.1.val) (α₂ ^ a.2.val) P = 0}
  add_mem' {P₁ P₂} hP₁ hP₂ a ha := by rw [evalAbelianWord_add, hP₁ a ha, hP₂ a ha, add_zero]
  zero_mem' a _ := evalAbelianWord_zero (α₁ ^ a.1.val) (α₂ ^ a.2.val)
  smul_mem' r {P} hP a ha := by rw [evalAbelianWord_smul, hP a ha, mul_zero]

/-- Defining equation for `abelianCodeOfDefiningSet`. -/
theorem abelianCodeOfDefiningSet_def (F : Type*) [Field F] [Field E] [Algebra F E]
    [NeZero r₁] [NeZero r₂] (α₁ α₂ : E) (D : Finset (ZMod r₁ × ZMod r₂)) :
    (abelianCodeOfDefiningSet F α₁ α₂ D : Set (ZMod r₁ × ZMod r₂ → F)) =
      {P : ZMod r₁ × ZMod r₂ → F |
        ∀ a ∈ D, evalAbelianWord (α₁ ^ a.1.val) (α₂ ^ a.2.val) P = 0} := by
  rw [abelianCodeOfDefiningSet]; rfl

@[simp, grind =]
theorem mem_abelianCodeOfDefiningSet_iff [Field F] [Field E] [Algebra F E] [NeZero r₁] [NeZero r₂]
    {α₁ α₂ : E} {D : Finset (ZMod r₁ × ZMod r₂)} {P : ZMod r₁ × ZMod r₂ → F} :
    P ∈ abelianCodeOfDefiningSet F α₁ α₂ D ↔
      ∀ a ∈ D, evalAbelianWord (α₁ ^ a.1.val) (α₂ ^ a.2.val) P = 0 :=
  Iff.rfl

/-- The defining set of `abelianCodeOfDefiningSet F α₁ α₂ D` always contains `D`. -/
theorem coe_subset_abelianDefiningSet_abelianCodeOfDefiningSet [Field F] [Field E] [Algebra F E]
    [NeZero r₁] [NeZero r₂] (α₁ α₂ : E) (D : Finset (ZMod r₁ × ZMod r₂)) :
    (D : Set (ZMod r₁ × ZMod r₂)) ⊆
      abelianDefiningSet α₁ α₂ (abelianCodeOfDefiningSet F α₁ α₂ D) :=
  fun a ha _ hP ↦ hP a ha

/-- Canonical $F$-linear isomorphism identifying the ambient 2D coordinate space
`ZMod r₁ × ZMod r₂ → F` with the bivariate quotient algebra
$\mathbb{A}(r_1, r_2) = F[X_1, X_2] / \langle X_1^{r_1} - 1, X_2^{r_2} - 1 \rangle$
via `InformationTheory.bivariateQuotAlgEquiv` and `InformationTheory.groupAlgebraEquivFun`. -/
noncomputable def abelianAlgebraEquiv (F : Type*) [Field F] (r₁ r₂ : ℕ) [NeZero r₁] [NeZero r₂] :
    (MvPolynomial (Fin 2) F ⧸
      Ideal.span ({MvPolynomial.X 0 ^ r₁ - 1, MvPolynomial.X 1 ^ r₂ - 1} :
        Set (MvPolynomial (Fin 2) F))) ≃ₗ[F] (ZMod r₁ × ZMod r₂ → F) :=
  (InformationTheory.bivariateQuotAlgEquiv F r₁ r₂).toLinearEquiv.trans
    InformationTheory.groupAlgebraEquivFun

private noncomputable def torusEvalAlgHom [Field F] [Field E] [Algebra F E] [NeZero r₁] [NeZero r₂]
    (ζ₁ ζ₂ : E) (hζ₁ : ζ₁ ^ r₁ = 1) (hζ₂ : ζ₂ ^ r₂ = 1) :
    AddMonoidAlgebra F (ZMod r₁ × ZMod r₂) →ₐ[F] E :=
  AddMonoidAlgebra.lift F E (ZMod r₁ × ZMod r₂)
    { toFun := fun g ↦ ζ₁ ^ g.toAdd.1.val * ζ₂ ^ g.toAdd.2.val
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add]
        have hp1 : ζ₁ ^ ((g₁.toAdd.1.val + g₂.toAdd.1.val) % r₁) =
            ζ₁ ^ g₁.toAdd.1.val * ζ₁ ^ g₂.toAdd.1.val := by
          conv_rhs =>
            rw [← pow_add, ← Nat.div_add_mod (g₁.toAdd.1.val + g₂.toAdd.1.val) r₁,
              pow_add, pow_mul, hζ₁, one_pow, one_mul]
        have hp2 : ζ₂ ^ ((g₁.toAdd.2.val + g₂.toAdd.2.val) % r₂) =
            ζ₂ ^ g₁.toAdd.2.val * ζ₂ ^ g₂.toAdd.2.val := by
          conv_rhs =>
            rw [← pow_add, ← Nat.div_add_mod (g₁.toAdd.2.val + g₂.toAdd.2.val) r₂,
              pow_add, pow_mul, hζ₂, one_pow, one_mul]
        rw [hp1, hp2]; ring }

private lemma torusEvalAlgHom_eq [Field F] [Field E] [Algebra F E] [NeZero r₁] [NeZero r₂]
    (ζ₁ ζ₂ : E) (hζ₁ : ζ₁ ^ r₁ = 1) (hζ₂ : ζ₂ ^ r₂ = 1)
    (f : AddMonoidAlgebra F (ZMod r₁ × ZMod r₂)) :
    torusEvalAlgHom (F := F) ζ₁ ζ₂ hζ₁ hζ₂ f =
      evalAbelianWord ζ₁ ζ₂ (InformationTheory.groupAlgebraEquivFun f) := by
  induction f using AddMonoidAlgebra.induction_on with
  | of m =>
    have hof : (AddMonoidAlgebra.of F (ZMod r₁ × ZMod r₂)) (Multiplicative.ofAdd m) =
        AddMonoidAlgebra.single m (1 : F) := rfl
    rw [hof, torusEvalAlgHom, AddMonoidAlgebra.lift_single, one_smul]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [InformationTheory.groupAlgebraEquivFun_single, evalAbelianWord_def,
      Finset.sum_eq_single m]
    · simp
    · intro i _ him; simp [Pi.single_eq_of_ne him]
    · exact fun hm ↦ absurd (Finset.mem_univ m) hm
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, map_add, evalAbelianWord_add, ih₁, ih₂]
  | smul r f ih =>
    rw [map_smul, map_smul, Algebra.smul_def, evalAbelianWord_smul, ih, ← Algebra.smul_def]

/-- Two-dimensional evaluation `evalAbelianWord (α₁ ^ a₁) (α₂ ^ a₂)` corresponds under
`abelianAlgebraEquiv` to polynomial evaluation in $\mathbb{A}(r_1, r_2)$, so
`abelianCodeOfDefiningSet F α₁ α₂ D` is the image of an ideal in $\mathbb{A}(r_1, r_2)$. -/
noncomputable def abelianCodeIdealOfDefiningSet (F : Type*) [Field F] [Field E] [Algebra F E]
    [NeZero r₁] [NeZero r₂] {α₁ α₂ : E} (hα₁ : α₁ ^ r₁ = 1) (hα₂ : α₂ ^ r₂ = 1)
    (D : Finset (ZMod r₁ × ZMod r₂)) :
    Ideal (MvPolynomial (Fin 2) F ⧸
      Ideal.span ({MvPolynomial.X 0 ^ r₁ - 1, MvPolynomial.X 1 ^ r₂ - 1} :
        Set (MvPolynomial (Fin 2) F))) :=
  let S := MvPolynomial (Fin 2) F ⧸
    Ideal.span ({MvPolynomial.X 0 ^ r₁ - 1, MvPolynomial.X 1 ^ r₂ - 1} :
      Set (MvPolynomial (Fin 2) F))
  let e : S ≃ₐ[F] AddMonoidAlgebra F (ZMod r₁ × ZMod r₂) :=
    InformationTheory.bivariateQuotAlgEquiv F r₁ r₂
  { carrier := {x : S | abelianAlgebraEquiv F r₁ r₂ x ∈ abelianCodeOfDefiningSet F α₁ α₂ D}
    zero_mem' := by
      change abelianAlgebraEquiv F r₁ r₂ 0 ∈ abelianCodeOfDefiningSet F α₁ α₂ D
      rw [map_zero]
      exact Submodule.zero_mem _
    add_mem' {x y} hx hy := by
      change abelianAlgebraEquiv F r₁ r₂ (x + y) ∈ abelianCodeOfDefiningSet F α₁ α₂ D
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    smul_mem' c {x} hx := by
      change abelianAlgebraEquiv F r₁ r₂ (c * x) ∈ abelianCodeOfDefiningSet F α₁ α₂ D
      intro a ha
      let ζ₁ := α₁ ^ a.1.val
      let ζ₂ := α₂ ^ a.2.val
      have hζ₁ : ζ₁ ^ r₁ = 1 := by rw [← pow_mul, mul_comm, pow_mul, hα₁, one_pow]
      have hζ₂ : ζ₂ ^ r₂ = 1 := by rw [← pow_mul, mul_comm, pow_mul, hα₂, one_pow]
      have heq : ∀ z : S,
          evalAbelianWord ζ₁ ζ₂ (abelianAlgebraEquiv F r₁ r₂ z) =
            torusEvalAlgHom (F := F) ζ₁ ζ₂ hζ₁ hζ₂ (e z) := fun z ↦
        (torusEvalAlgHom_eq (F := F) ζ₁ ζ₂ hζ₁ hζ₂ (e z)).symm
      rw [heq (c * x), map_mul e c x, map_mul, ← heq x, hx a ha, mul_zero] }

/-- The defining set of a 2D abelian code over a finite field is closed under multiplication by
$|F|$ on both coordinates. -/
theorem mul_mem_abelianDefiningSet [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero r₁] [NeZero r₂] {α₁ α₂ : E} (hα₁ : α₁ ^ r₁ = 1) (hα₂ : α₂ ^ r₂ = 1)
    (C : TauCeti.LinearCode F (ZMod r₁ × ZMod r₂)) {a : ZMod r₁ × ZMod r₂}
    (ha : a ∈ abelianDefiningSet α₁ α₂ C) :
    (a.1 * (Fintype.card F : ZMod r₁), a.2 * (Fintype.card F : ZMod r₂)) ∈
      abelianDefiningSet α₁ α₂ C := by
  intro P hP
  have h1 : α₁ ^ (a.1 * (Fintype.card F : ZMod r₁)).val = (α₁ ^ a.1.val) ^ Fintype.card F :=
    (pow_val_pow_eq_pow_val_mul_natCast hα₁ a.1 (Fintype.card F)).symm
  have h2 : α₂ ^ (a.2 * (Fintype.card F : ZMod r₂)).val = (α₂ ^ a.2.val) ^ Fintype.card F :=
    (pow_val_pow_eq_pow_val_mul_natCast hα₂ a.2 (Fintype.card F)).symm
  have hpow :
      evalAbelianWord ((α₁ ^ a.1.val) ^ Fintype.card F) ((α₂ ^ a.2.val) ^ Fintype.card F) P =
        (evalAbelianWord (α₁ ^ a.1.val) (α₂ ^ a.2.val) P) ^ Fintype.card F := by
    simp_rw [← frobeniusCardHom_apply (F := F) (E := E)]
    simp only [evalAbelianWord_def, map_sum, map_mul, map_pow, frobeniusCardHom_algebraMap]
  rw [h1, h2, hpow, ha P hP, zero_pow Fintype.card_ne_zero]

/-- Any finset coinciding with `abelianDefiningSet α₁ α₂ C` is closed under $q$-orbits. -/
theorem isQOrbitClosed_abelianDefiningSet [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero r₁] [NeZero r₂] {α₁ α₂ : E} (hα₁ : α₁ ^ r₁ = 1) (hα₂ : α₂ ^ r₂ = 1)
    (C : TauCeti.LinearCode F (ZMod r₁ × ZMod r₂))
    (D : Finset (ZMod r₁ × ZMod r₂))
    (hD : (D : Set (ZMod r₁ × ZMod r₂)) = abelianDefiningSet α₁ α₂ C) :
    IsQOrbitClosed (Fintype.card F) r₁ r₂ D := by
  intro a ha
  rw [← Finset.mem_coe, hD] at ha ⊢
  exact mul_mem_abelianDefiningSet hα₁ hα₂ C ha

end AbelianCodes

end Papers.arxiv_2401_16911
