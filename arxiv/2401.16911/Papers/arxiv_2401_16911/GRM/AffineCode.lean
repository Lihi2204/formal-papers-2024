module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.GRM.GroupAlgebra

/-!
# Extended Cyclic Codes, Affine-Invariant Codes, and Extended Defining Sets

Formalization of Section IV (`\label{GRMcodes}`, Definitions 11–12) of José Joaquín Bernal,
*"Generalized Reed-Muller codes: A new construction of information sets"* (`arXiv:2401.16911v1`):

* Extended cyclic codes `IsExtendedCyclicCode` and affine-invariant codes `IsAffineInvariantCode`
  under `TauCeti.permutationAut` (Definition 11, `main.tex` lines 253–267).
* Extended evaluation functionals `evalExtendedWord` ($\phi_s$ with $0^0 = 1$), extended defining
  sets `extendedDefiningSet`, extended cyclic codes `extendedCodeOfDefiningSet`, coset closure,
  equivalence with `TauCeti.parityExtension`, defining-set uniqueness on `ZMod n` (when
  $0 \notin D(\mathcal{C}^*)$) and unconditionally on `Fin (n + 1)` (`extendedFullDefiningSet`).

## Main declarations

* `Papers.«arxiv-2401.16911».IsExtendedCyclicCode`,
  `Papers.«arxiv-2401.16911».affineEquivRing`,
  `Papers.«arxiv-2401.16911».affineCoordPerm`,
  `Papers.«arxiv-2401.16911».IsAffineInvariantCode`.
* `Papers.«arxiv-2401.16911».evalExtendedWord`,
  `Papers.«arxiv-2401.16911».extendedDefiningSet`,
  `Papers.«arxiv-2401.16911».extendedCodeOfDefiningSet`,
  `Papers.«arxiv-2401.16911».zero_mem_extendedDefiningSet_of_isExtendedCyclicCode`,
  `Papers.«arxiv-2401.16911».mul_mem_extendedDefiningSet`,
  `Papers.«arxiv-2401.16911».extendedCodeOfDefiningSet_eq_parityExtension`,
  `Papers.«arxiv-2401.16911».extendedDefiningSet_extendedCodeOfDefiningSet`,
  `Papers.«arxiv-2401.16911».eq_extendedCodeOfDefiningSet_of_isExtendedCyclicCode`,
  `Papers.«arxiv-2401.16911».eq_of_extendedDefiningSet_eq_of_isExtendedCyclicCode`,
  `Papers.«arxiv-2401.16911».extendedFullDefiningSet`,
  `Papers.«arxiv-2401.16911».eq_of_extendedFullDefiningSet_eq_of_isExtendedCyclicCode`.

## Source correspondence

* `main.tex`: `\label{GRMcodes}` (lines 253–291), including
  Definition 11 (`IsExtendedCyclicCode`, `IsAffineInvariantCode`, lines 260–267) and
  Definition 12 (`evalExtendedWord`, `extendedDefiningSet`, lines 278–291).

## Formalization Notes

* In Definition 12 (`main.tex` line 280), the printed formula omits the scalar factor $b$ before
  $0^s$ in $\phi_s(b X^0 + \sum_{i=0}^{n-1} a_i X^{\alpha^i}) = b \cdot 0^s + \sum_{i=0}^{n-1}
  a_i \alpha^{i s}$ (and line 278 writes $\phi_s : \mathbb{F} G \to G$ rather than $E$).
* See `GRM/AffineInvariance.lean` and `README.md#formalization-notes` for the false converse at
  `main.tex` lines
  289–290 and the $0 \notin D(\mathcal{C}^*)$ parity-coordinate boundary at line 291.
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

/-! ### 1. Extended cyclic codes, affine-invariant codes, and extended defining sets -/

section ExtendedAndAffineCodes

variable {F E : Type*} {n : ℕ}

/-- A linear code $\mathcal{C}$ on `Option (ZMod n)` (where `none` indexes $X^0$ and `some i`
indexes $X^{\alpha^i}$) is an *extended cyclic code* if it is invariant under cyclic shift of the
`some` coordinates while fixing `none`, and every codeword has total coordinate sum zero. -/
def IsExtendedCyclicCode [Field F] [NeZero n]
    (C : TauCeti.LinearCode F (Option (ZMod n))) : Prop :=
  (∀ c ∈ C, (fun j : Option (ZMod n) ↦ j.elim (c none) (fun i ↦ c (some (i + 1)))) ∈ C) ∧
    (∀ c ∈ C, ∑ j : Option (ZMod n), c j = 0)

/-- Defining equation for `IsExtendedCyclicCode`. -/
theorem isExtendedCyclicCode_def [Field F] [NeZero n]
    (C : TauCeti.LinearCode F (Option (ZMod n))) :
    IsExtendedCyclicCode C ↔
      (∀ c ∈ C, (fun j : Option (ZMod n) ↦ j.elim (c none) (fun i ↦ c (some (i + 1)))) ∈ C) ∧
        (∀ c ∈ C, ∑ j : Option (ZMod n), c j = 0) := by
  rw [IsExtendedCyclicCode]

@[simp, grind =]
theorem isExtendedCyclicCode_iff [Field F] [NeZero n]
    {C : TauCeti.LinearCode F (Option (ZMod n))} :
    IsExtendedCyclicCode C ↔
      (∀ c ∈ C, (fun j : Option (ZMod n) ↦ j.elim (c none) (fun i ↦ c (some (i + 1)))) ∈ C) ∧
        (∀ c ∈ C, ∑ j : Option (ZMod n), c j = 0) := by
  rw [IsExtendedCyclicCode]

private lemma pow_val_add_eq_mul [Monoid E] [NeZero n] {ζ : E} (hζ : ζ ^ n = 1) (i j : ZMod n) :
    ζ ^ (i + j).val = ζ ^ i.val * ζ ^ j.val := by
  rw [← pow_add, ← Nat.div_add_mod (i.val + j.val) n, ← ZMod.val_add,
    pow_add, pow_mul, hζ, one_pow, one_mul]

private lemma evalCyclicWord_shift [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n]
    {ζ : E} (hζ : ζ ^ n = 1) (x : ZMod n → F) :
    evalCyclicWord ζ (fun i : ZMod n ↦ x (i + 1)) =
      evalCyclicWord ζ x * ζ ^ (-1 : ZMod n).val := by
  simp only [evalCyclicWord_def, Finset.sum_mul]
  have hpow : ∀ i : ZMod n, ζ ^ i.val = ζ ^ (i + 1).val * ζ ^ (-1 : ZMod n).val := fun i ↦ by
    have hi : i = (i + 1) + (-1 : ZMod n) := by ring
    conv_lhs => rw [hi]
    exact pow_val_add_eq_mul hζ (i + 1) (-1)
  have hterm : ∀ i : ZMod n,
      algebraMap F E (x (i + 1)) * ζ ^ i.val =
        algebraMap F E (x (i + 1)) * ζ ^ (i + 1).val * ζ ^ (-1 : ZMod n).val := fun i ↦ by
    rw [hpow i, mul_assoc]
  simp_rw [hterm]
  exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod n))
    (fun i : ZMod n ↦ algebraMap F E (x (i + 1)) * ζ ^ (i + 1).val * ζ ^ (-1 : ZMod n).val)
    (fun j : ZMod n ↦ algebraMap F E (x j) * ζ ^ j.val * ζ ^ (-1 : ZMod n).val)
    fun _ ↦ rfl

/-- The parity extension of any cyclic code `cyclicCodeOfDefiningSet F α Dstar` (with $\alpha^n =
1$) is an extended cyclic code. -/
theorem isExtendedCyclicCode_parityExtension_cyclicCodeOfDefiningSet [Field F] [Field E]
    [Algebra F E] [NeZero n] {α : E} (hα : α ^ n = 1) (Dstar : Finset (ZMod n)) :
    IsExtendedCyclicCode
      (TauCeti.parityExtension (cyclicCodeOfDefiningSet F α Dstar)) := by
  rw [isExtendedCyclicCode_iff]
  refine ⟨fun c hc ↦ ?_, fun c hc ↦ (TauCeti.mem_parityExtension.mp hc).2⟩
  obtain ⟨hc_mem, hc_sum⟩ := TauCeti.mem_parityExtension.mp hc
  rw [TauCeti.mem_parityExtension, mem_cyclicCodeOfDefiningSet_iff]
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · have hζ : (α ^ a.val) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hα, one_pow]
    change evalCyclicWord (α ^ a.val) (fun i : ZMod n ↦ (c ∘ some) (i + 1)) = 0
    rw [evalCyclicWord_shift hζ (c ∘ some),
      mem_cyclicCodeOfDefiningSet_iff.mp hc_mem a ha, zero_mul]
  · rw [Fintype.sum_option] at hc_sum ⊢
    dsimp only [Option.elim]
    have hshift : (∑ i : ZMod n, c (some (i + 1))) = ∑ i : ZMod n, c (some i) :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod n))
        (fun i : ZMod n ↦ c (some (i + 1))) (fun i : ZMod n ↦ c (some i)) fun _ ↦ rfl
    rw [hshift]
    exact hc_sum

/-- The affine bijection $x \mapsto a x + b$ on a ring $E$ for $a \in E^\times$ and $b \in E$. -/
def affineEquivRing [Ring E] (a : Eˣ) (b : E) : Equiv.Perm E where
  toFun x := (a : E) * x + b
  invFun y := (↑a⁻¹ : E) * (y - b)
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

@[simp, grind =]
theorem affineEquivRing_apply [Ring E] (a : Eˣ) (b : E) (x : E) :
    affineEquivRing a b x = (a : E) * x + b := by
  rw [affineEquivRing]; rfl

@[simp, grind =]
theorem affineEquivRing_symm_apply [Ring E] (a : Eˣ) (b : E) (y : E) :
    (affineEquivRing a b).symm y = (↑a⁻¹ : E) * (y - b) := by
  rw [affineEquivRing]; rfl

/-- The coordinate permutation on `Option (ZMod n)` induced by an affine transformation
$x \mapsto a x + b$ on $E$ via an enumeration `enumG : Option (ZMod n) ≃ E` of $E$. -/
def affineCoordPerm [Ring E] (enumG : Option (ZMod n) ≃ E) (a : Eˣ) (b : E) :
    Equiv.Perm (Option (ZMod n)) :=
  enumG.trans ((affineEquivRing a b).trans enumG.symm)

theorem affineCoordPerm_def [Ring E] (enumG : Option (ZMod n) ≃ E) (a : Eˣ) (b : E) :
    affineCoordPerm enumG a b = enumG.trans ((affineEquivRing a b).trans enumG.symm) := by
  rw [affineCoordPerm]

@[simp, grind =]
theorem affineCoordPerm_apply [Ring E] (enumG : Option (ZMod n) ≃ E) (a : Eˣ) (b : E)
    (j : Option (ZMod n)) :
    affineCoordPerm enumG a b j = enumG.symm ((a : E) * enumG j + b) := by
  rw [affineCoordPerm_def]; simp

/-- A linear code $\mathcal{C}$ on `Option (ZMod n)` is an *affine-invariant code* with respect to
an enumeration `enumG : Option (ZMod n) ≃ E` if it is an extended cyclic code and every affine
coordinate permutation $x \mapsto a x + b$ ($a \in E^\times, b \in E$) belongs to its permutation
automorphism group `TauCeti.permutationAut C`. -/
def IsAffineInvariantCode [Field F] [Ring E] [NeZero n] (enumG : Option (ZMod n) ≃ E)
    (C : TauCeti.LinearCode F (Option (ZMod n))) : Prop :=
  IsExtendedCyclicCode C ∧
    ∀ (a : Eˣ) (b : E),
      LinearEquiv.funCongrLeft F F (affineCoordPerm enumG a b).symm ∈ TauCeti.permutationAut C

theorem isAffineInvariantCode_def [Field F] [Ring E] [NeZero n] (enumG : Option (ZMod n) ≃ E)
    (C : TauCeti.LinearCode F (Option (ZMod n))) :
    IsAffineInvariantCode enumG C ↔
      IsExtendedCyclicCode C ∧
        ∀ (a : Eˣ) (b : E),
          LinearEquiv.funCongrLeft F F (affineCoordPerm enumG a b).symm ∈
            TauCeti.permutationAut C := by
  rw [IsAffineInvariantCode]

@[simp, grind =]
theorem isAffineInvariantCode_iff [Field F] [Ring E] [NeZero n] {enumG : Option (ZMod n) ≃ E}
    {C : TauCeti.LinearCode F (Option (ZMod n))} :
    IsAffineInvariantCode enumG C ↔
      IsExtendedCyclicCode C ∧
        ∀ (a : Eˣ) (b : E),
          LinearEquiv.funCongrLeft F F (affineCoordPerm enumG a b).symm ∈
            TauCeti.permutationAut C := by
  rw [IsAffineInvariantCode]

theorem IsAffineInvariantCode.isExtendedCyclicCode [Field F] [Ring E] [NeZero n]
    {enumG : Option (ZMod n) ≃ E} {C : TauCeti.LinearCode F (Option (ZMod n))}
    (hC : IsAffineInvariantCode enumG C) : IsExtendedCyclicCode C :=
  (isAffineInvariantCode_iff.mp hC).1

/-- The extended evaluation map $\phi_s : F^{\mathrm{Option}(\mathbb{Z}_n)} \to E$:
$\phi_s(b X^0 + \sum_{i=0}^{n-1} a_i X^{\alpha^i}) = b \cdot 0^s +
\sum_{i=0}^{n-1} a_i \alpha^{i s}$ with the convention $0^0 = 1$. -/
def evalExtendedWord [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n] (α : E) (s : ℕ)
    (c : Option (ZMod n) → F) : E :=
  algebraMap F E (c none) * (0 : E) ^ s +
    ∑ i : ZMod n, algebraMap F E (c (some i)) * (α ^ s) ^ i.val

theorem evalExtendedWord_def [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n] (α : E)
    (s : ℕ) (c : Option (ZMod n) → F) :
    evalExtendedWord α s c =
      algebraMap F E (c none) * (0 : E) ^ s +
        ∑ i : ZMod n, algebraMap F E (c (some i)) * (α ^ s) ^ i.val := by
  rw [evalExtendedWord]

theorem evalExtendedWord_add [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n] (α : E)
    (s : ℕ) (c₁ c₂ : Option (ZMod n) → F) :
    evalExtendedWord α s (c₁ + c₂) = evalExtendedWord α s c₁ + evalExtendedWord α s c₂ := by
  simp only [evalExtendedWord_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  ring

theorem evalExtendedWord_smul [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n] (α : E)
    (s : ℕ) (a : F) (c : Option (ZMod n) → F) :
    evalExtendedWord α s (a • c) = algebraMap F E a * evalExtendedWord α s c := by
  simp only [evalExtendedWord_def, Pi.smul_apply, smul_eq_mul, map_mul, mul_add, mul_assoc,
    Finset.mul_sum]

/-- At $s = 0$, `evalExtendedWord α 0 c` is the sum of all coordinates of $c$ in $E$ ($0^0 = 1$). -/
theorem evalExtendedWord_zero [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n] (α : E)
    (c : Option (ZMod n) → F) :
    evalExtendedWord α 0 c = ∑ j : Option (ZMod n), algebraMap F E (c j) := by
  simp [evalExtendedWord_def, Fintype.sum_option]

/-- For $s > 0$, `evalExtendedWord α s c` agrees with `evalCyclicWord (α ^ s) (c ∘ some)` (since
$0^s = 0$). -/
theorem evalExtendedWord_of_pos [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n] (α : E)
    {s : ℕ} (hs : 0 < s) (c : Option (ZMod n) → F) :
    evalExtendedWord α s c = evalCyclicWord (α ^ s) (c ∘ some) := by
  rw [evalExtendedWord_def, zero_pow hs.ne', mul_zero, zero_add, evalCyclicWord_def]
  rfl

/-- The defining set $D(\mathcal{C}) = \{s \in \mathbb{Z}_n \mid \forall c \in \mathcal{C},
\phi_s(c) = 0\}$ of an extended code $\mathcal{C}$ on `Option (ZMod n)`. -/
def extendedDefiningSet [Field F] [Field E] [Algebra F E] [NeZero n] (α : E)
    (C : TauCeti.LinearCode F (Option (ZMod n))) : Set (ZMod n) :=
  {s : ZMod n | ∀ c ∈ C, evalExtendedWord α s.val c = 0}

theorem extendedDefiningSet_def [Field F] [Field E] [Algebra F E] [NeZero n] (α : E)
    (C : TauCeti.LinearCode F (Option (ZMod n))) :
    extendedDefiningSet α C = {s : ZMod n | ∀ c ∈ C, evalExtendedWord α s.val c = 0} := by
  rw [extendedDefiningSet]

@[simp, grind =]
theorem mem_extendedDefiningSet_iff [Field F] [Field E] [Algebra F E] [NeZero n] {α : E}
    {C : TauCeti.LinearCode F (Option (ZMod n))} {s : ZMod n} :
    s ∈ extendedDefiningSet α C ↔ ∀ c ∈ C, evalExtendedWord α s.val c = 0 := by
  rw [extendedDefiningSet_def]; rfl

/-- For any extended cyclic code $\mathcal{C}$, $0 \in D(\mathcal{C})$. -/
theorem zero_mem_extendedDefiningSet_of_isExtendedCyclicCode [Field F] [Field E] [Algebra F E]
    [NeZero n] (α : E) {C : TauCeti.LinearCode F (Option (ZMod n))}
    (hC : IsExtendedCyclicCode C) :
    (0 : ZMod n) ∈ extendedDefiningSet α C := by
  rw [mem_extendedDefiningSet_iff]
  intro c hc
  rw [ZMod.val_zero, evalExtendedWord_zero, ← map_sum,
    (isExtendedCyclicCode_iff.mp hC).2 c hc, map_zero]

/-- For any extended cyclic code $\mathcal{C}$ over a finite field $F$ with $|F| = q$ and
$\alpha^n = 1$, $D(\mathcal{C})$ is closed under multiplication by $q$. -/
theorem mul_mem_extendedDefiningSet [Field F] [Fintype F] [Field E] [Algebra F E] [NeZero n]
    {α : E} (hα : α ^ n = 1) {C : TauCeti.LinearCode F (Option (ZMod n))}
    (hC : IsExtendedCyclicCode C) {a : ZMod n} (ha : a ∈ extendedDefiningSet α C) :
    a * (Fintype.card F : ZMod n) ∈ extendedDefiningSet α C := by
  by_cases haq : a * (Fintype.card F : ZMod n) = 0
  · rw [haq]; exact zero_mem_extendedDefiningSet_of_isExtendedCyclicCode α hC
  · have ha0 : a ≠ 0 := by intro h; subst h; simp at haq
    have ha_pos : 0 < a.val := ZMod.val_pos.mpr ha0
    have haq_pos : 0 < (a * (Fintype.card F : ZMod n)).val := ZMod.val_pos.mpr haq
    rw [mem_extendedDefiningSet_iff] at ha ⊢
    intro c hc
    have hc_a : evalCyclicWord (α ^ a.val) (c ∘ some) = 0 := by
      rw [← evalExtendedWord_of_pos α ha_pos c]; exact ha c hc
    have hpow : α ^ (a * (Fintype.card F : ZMod n)).val = (α ^ a.val) ^ Fintype.card F :=
      (pow_val_pow_eq_pow_val_mul_natCast hα a (Fintype.card F)).symm
    rw [evalExtendedWord_of_pos α haq_pos c, hpow, ← aeval_zmodWordToPoly, aeval_pow_card_eq,
      aeval_zmodWordToPoly, hc_a, zero_pow Fintype.card_ne_zero]

/-- Any finset coinciding with `extendedDefiningSet α C` for an extended cyclic code `C` is closed
under $q$-cyclotomic cosets. -/
theorem isCyclotomicCosetClosed_extendedDefiningSet [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero n] {α : E} (hα : α ^ n = 1) {C : TauCeti.LinearCode F (Option (ZMod n))}
    (hC : IsExtendedCyclicCode C) (D : Finset (ZMod n))
    (hD : (D : Set (ZMod n)) = extendedDefiningSet α C) :
    IsCyclotomicCosetClosed (Fintype.card F) n D := by
  rw [isCyclotomicCosetClosed_iff]
  intro a ha
  rw [← Finset.mem_coe, hD] at ha ⊢
  exact mul_mem_extendedDefiningSet hα hC ha

/-- The extended code on `Option (ZMod n)` determined by an extended defining set
$D \subseteq \mathbb{Z}_n$: $\{c : \mathrm{Option}(\mathbb{Z}_n) \to F \mid \forall s \in D,\,
\phi_s(c) = 0\}$. -/
def extendedCodeOfDefiningSet (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    [NeZero n] (α : E) (D : Finset (ZMod n)) : TauCeti.LinearCode F (Option (ZMod n)) where
  carrier := {c : Option (ZMod n) → F | ∀ s ∈ D, evalExtendedWord α s.val c = 0}
  add_mem' {c₁ c₂} hc₁ hc₂ s hs := by rw [evalExtendedWord_add, hc₁ s hs, hc₂ s hs, add_zero]
  zero_mem' s _ := by
    have h0 : evalExtendedWord α s.val (0 : Option (ZMod n) → F) = 0 := by
      simp [evalExtendedWord_def]
    exact h0
  smul_mem' r {c} hc s hs := by rw [evalExtendedWord_smul, hc s hs, mul_zero]

theorem extendedCodeOfDefiningSet_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    [NeZero n] (α : E) (D : Finset (ZMod n)) :
    (extendedCodeOfDefiningSet F α D : Set (Option (ZMod n) → F)) =
      {c : Option (ZMod n) → F | ∀ s ∈ D, evalExtendedWord α s.val c = 0} := by
  rw [extendedCodeOfDefiningSet]
  rfl

@[simp, grind =]
theorem mem_extendedCodeOfDefiningSet_iff [Field F] [Field E] [Algebra F E] [NeZero n]
    {α : E} {D : Finset (ZMod n)} {c : Option (ZMod n) → F} :
    c ∈ extendedCodeOfDefiningSet F α D ↔ ∀ s ∈ D, evalExtendedWord α s.val c = 0 := by
  rw [← SetLike.mem_coe, extendedCodeOfDefiningSet_def]; rfl

/-- Whenever $0 \in D$, `extendedCodeOfDefiningSet F α D` coincides with the parity extension of
`cyclicCodeOfDefiningSet F α (D.erase 0)`. -/
theorem extendedCodeOfDefiningSet_eq_parityExtension [Field F] [Field E] [Algebra F E] [NeZero n]
    (α : E) {D : Finset (ZMod n)} (h0 : (0 : ZMod n) ∈ D) :
    extendedCodeOfDefiningSet F α D =
      TauCeti.parityExtension (cyclicCodeOfDefiningSet F α (D.erase 0)) := by
  ext c
  rw [mem_extendedCodeOfDefiningSet_iff, TauCeti.mem_parityExtension,
    mem_cyclicCodeOfDefiningSet_iff]
  constructor
  · intro hc
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · obtain ⟨hs0, hsD⟩ := Finset.mem_erase.mp hs
      rw [← evalExtendedWord_of_pos α (ZMod.val_pos.mpr hs0)]
      exact hc s hsD
    · have hc0 := hc 0 h0
      rw [ZMod.val_zero, evalExtendedWord_zero, ← map_sum] at hc0
      exact (algebraMap F E).injective (hc0.trans (map_zero _).symm)
  · rintro ⟨hc_cyc, hc_sum⟩ s hs
    by_cases hs0 : s = 0
    · subst hs0
      rw [ZMod.val_zero, evalExtendedWord_zero, ← map_sum, hc_sum, map_zero]
    · rw [evalExtendedWord_of_pos α (ZMod.val_pos.mpr hs0)]
      exact hc_cyc s (Finset.mem_erase.mpr ⟨hs0, hs⟩)

/-- Whenever $0 \in D$ and $\alpha^n = 1$, `extendedCodeOfDefiningSet F α D` is an extended cyclic
code. -/
theorem isExtendedCyclicCode_extendedCodeOfDefiningSet [Field F] [Field E] [Algebra F E]
    [NeZero n] {α : E} (hα : α ^ n = 1) {D : Finset (ZMod n)} (h0 : (0 : ZMod n) ∈ D) :
    IsExtendedCyclicCode (extendedCodeOfDefiningSet F α D) := by
  rw [extendedCodeOfDefiningSet_eq_parityExtension α h0]
  exact isExtendedCyclicCode_parityExtension_cyclicCodeOfDefiningSet hα (D.erase 0)

/-- Zero always belongs to the extended defining set of any parity-extended code. -/
theorem zero_mem_extendedDefiningSet_parityExtension [Field F] [Field E] [Algebra F E] [NeZero n]
    (α : E) (Cstar : TauCeti.LinearCode F (ZMod n)) :
    (0 : ZMod n) ∈ extendedDefiningSet α (TauCeti.parityExtension Cstar) := by
  rw [mem_extendedDefiningSet_iff]
  intro c hc
  rw [ZMod.val_zero, evalExtendedWord_zero, ← map_sum,
    (TauCeti.mem_parityExtension.mp hc).2, map_zero]

/-- For $s \ne 0$, $s$ belongs to the extended defining set of `TauCeti.parityExtension Cstar` iff
$s$ belongs to the cyclic defining set of `Cstar`. -/
theorem mem_extendedDefiningSet_parityExtension_iff_of_ne_zero [Field F] [Field E] [Algebra F E]
    [NeZero n] (α : E) (Cstar : TauCeti.LinearCode F (ZMod n)) {s : ZMod n} (hs : s ≠ 0) :
    s ∈ extendedDefiningSet α (TauCeti.parityExtension Cstar) ↔ s ∈ cyclicDefiningSet α Cstar := by
  have hs_pos : 0 < s.val := ZMod.val_pos.mpr hs
  simp only [mem_extendedDefiningSet_iff, mem_cyclicDefiningSet_iff,
    evalExtendedWord_of_pos α hs_pos]
  refine ⟨fun h x hx ↦ ?_, fun h c hc ↦ h (c ∘ some) (TauCeti.mem_parityExtension.mp hc).1⟩
  have hcomp : TauCeti.parityExtend x ∘ some = x := by ext i; simp
  have hmem : TauCeti.parityExtend x ∈ TauCeti.parityExtension Cstar :=
    TauCeti.mem_parityExtension.mpr ⟨by rwa [hcomp], TauCeti.sum_parityExtend x⟩
  simpa [hcomp] using h (TauCeti.parityExtend x) hmem

/-- Recovery of the defining set: when $\gcd(|F|, n) = 1$, $\alpha$ is a primitive $n$-th root
of unity, $0 \in D$, and $D$ is $q$-cyclotomic-coset closed,
`extendedDefiningSet α (extendedCodeOfDefiningSet F α D) = D`. -/
theorem extendedDefiningSet_extendedCodeOfDefiningSet [Field F] [Fintype F] [Field E]
    [Algebra F E] [NeZero n] (hqn : Nat.Coprime (Fintype.card F) n) {α : E}
    (hα : IsPrimitiveRoot α n) {D : Finset (ZMod n)} (h0 : (0 : ZMod n) ∈ D)
    (hD : IsCyclotomicCosetClosed (Fintype.card F) n D) :
    extendedDefiningSet α (extendedCodeOfDefiningSet F α D) = (D : Set (ZMod n)) := by
  have hD_erase : IsCyclotomicCosetClosed (Fintype.card F) n (D.erase 0) := by
    rw [isCyclotomicCosetClosed_iff]
    intro a ha
    obtain ⟨ha0, haD⟩ := Finset.mem_erase.mp ha
    refine Finset.mem_erase.mpr ⟨fun hmul ↦ ha0 ?_, isCyclotomicCosetClosed_iff.mp hD a haD⟩
    exact (ZMod.isUnit_iff_coprime (Fintype.card F) n).mpr hqn |>.mul_left_eq_zero.mp hmul
  rw [extendedCodeOfDefiningSet_eq_parityExtension α h0]
  ext s
  by_cases hs : s = 0
  · subst hs
    simp only [Finset.mem_coe, h0, iff_true]
    exact zero_mem_extendedDefiningSet_parityExtension α _
  · rw [Finset.mem_coe, mem_extendedDefiningSet_parityExtension_iff_of_ne_zero α _ hs,
      cyclicDefiningSet_cyclicCodeOfDefiningSet hqn hα (D.erase 0) hD_erase, Finset.mem_coe,
      Finset.mem_erase, and_iff_right hs]

/-- Every extended cyclic code on `Option (ZMod n)` equals the parity extension of its punctured
code `C.map (LinearMap.funLeft F F some)`. -/
theorem eq_parityExtension_punctured_of_isExtendedCyclicCode [Field F] [NeZero n]
    {C : TauCeti.LinearCode F (Option (ZMod n))} (hC : IsExtendedCyclicCode C) :
    C = TauCeti.parityExtension (C.map (LinearMap.funLeft F F some)) := by
  ext c
  rw [TauCeti.mem_parityExtension, Submodule.mem_map]
  constructor
  · intro hc
    exact ⟨⟨c, hc, rfl⟩, (isExtendedCyclicCode_iff.mp hC).2 c hc⟩
  · rintro ⟨⟨c', hc', hcc'⟩, hsum⟩
    have hsum' := (isExtendedCyclicCode_iff.mp hC).2 c' hc'
    have hsome : c ∘ some = c' ∘ some := hcc'.symm
    have hpe : c = c' := by
      rw [← TauCeti.parityExtend_comp_some hsum, ← TauCeti.parityExtend_comp_some hsum', hsome]
    exact hpe ▸ hc'

/-- The punctured code `C.map (LinearMap.funLeft F F some)` of any extended cyclic code `C` on
`Option (ZMod n)` reindexes to a cyclic code on `Fin n → F`. -/
theorem isCyclicCode_punctured_of_isExtendedCyclicCode [Field F] [NeZero n]
    {C : TauCeti.LinearCode F (Option (ZMod n))} (hC : IsExtendedCyclicCode C) :
    TauCeti.IsCyclicCode
      (TauCeti.reindex (C.map (LinearMap.funLeft F F some)) (ZMod.finEquiv n).toEquiv) := by
  have hiter : ∀ k : ℕ, ∀ c ∈ C,
      (fun j : Option (ZMod n) ↦ j.elim (c none) (fun i ↦ c (some (i + (k : ZMod n))))) ∈ C := by
    intro k
    induction k with
    | zero =>
      intro c hc
      convert hc using 1
      ext j
      cases j <;> simp
    | succ k ih =>
      intro c hc
      have hc' := (isExtendedCyclicCode_iff.mp hC).1 _ (ih c hc)
      convert hc' using 1
      ext j
      cases j with
      | none => rfl
      | some i =>
        dsimp only [Option.elim]
        rw [Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ZMod n)]
  have hback : ∀ c ∈ C,
      (fun j : Option (ZMod n) ↦ j.elim (c none) (fun i ↦ c (some (i - 1)))) ∈ C := by
    intro c hc
    have hk := hiter (n - 1) c hc
    have hneg : ((n - 1 : ℕ) : ZMod n) = -1 := by
      rw [Nat.cast_sub (NeZero.pos n), ZMod.natCast_self, zero_sub, Nat.cast_one]
    convert hk using 1
    ext j
    cases j with
    | none => rfl
    | some i =>
      dsimp only [Option.elim]
      rw [hneg, sub_eq_add_neg]
  rw [TauCeti.isCyclicCode_iff]
  intro v hv
  rw [TauCeti.mem_reindex] at hv ⊢
  obtain ⟨y, hy, hyv⟩ := hv
  obtain ⟨c, hc, hcy⟩ := Submodule.mem_map.mp hy
  refine ⟨fun i ↦ (hback c hc |> fun _ ↦ c (some (i - 1))),
    Submodule.mem_map.mpr ⟨_, hback c hc, rfl⟩, fun j ↦ ?_⟩
  rw [TauCeti.cyclicShift_apply, ← hyv ((TauCeti.cyclicShiftPerm n).symm j), ← hcy]
  dsimp only [LinearMap.funLeft_apply, Function.comp_apply]
  congr 2
  rcases n, ‹NeZero n› with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · apply ZMod.val_injective
    have hval : ∀ k : Fin (m + 1), (ZMod.finEquiv (m + 1) k).val = k.val := fun _ ↦ rfl
    change ((ZMod.finEquiv (m + 1) j - 1).val) =
      ((ZMod.finEquiv (m + 1) ((TauCeti.cyclicShiftPerm (m + 1)).symm j)).val)
    rw [hval, TauCeti.cyclicShiftPerm_symm_apply_val, Nat.add_sub_cancel,
      ← ZMod.val_natCast (m + 1) (j.val + m)]
    congr 1
    have hm1 : (m : ZMod (m + 1)) = -1 := eq_neg_of_add_eq_zero_left (by
      exact_mod_cast ZMod.natCast_self (m + 1))
    have hj : ((j.val : ℕ) : ZMod (m + 1)) = ZMod.finEquiv (m + 1) j := by
      rw [← hval j, ZMod.natCast_zmod_val]
    rw [Nat.cast_add, hj, hm1, sub_eq_add_neg]

/-- Distinct $q$-cyclotomic-coset-closed defining sets containing $0$ determine distinct extended
cyclic codes. -/
theorem extendedCodeOfDefiningSet_injOn [Field F] [Fintype F] [Field E] [Algebra F E] [NeZero n]
    (hqn : Nat.Coprime (Fintype.card F) n) {α : E} (hα : IsPrimitiveRoot α n)
    {D₁ D₂ : Finset (ZMod n)} (h0₁ : (0 : ZMod n) ∈ D₁) (h0₂ : (0 : ZMod n) ∈ D₂)
    (hD₁ : IsCyclotomicCosetClosed (Fintype.card F) n D₁)
    (hD₂ : IsCyclotomicCosetClosed (Fintype.card F) n D₂)
    (heq : extendedCodeOfDefiningSet F α D₁ = extendedCodeOfDefiningSet F α D₂) :
    D₁ = D₂ := by
  have hset : (D₁ : Set (ZMod n)) = (D₂ : Set (ZMod n)) := by
    rw [← extendedDefiningSet_extendedCodeOfDefiningSet hqn hα h0₁ hD₁,
      ← extendedDefiningSet_extendedCodeOfDefiningSet hqn hα h0₂ hD₂, heq]
  exact Finset.coe_injective hset

/-- Any extended cyclic code `C` on `Option (ZMod n)` whose parity coordinate is not identically
zero (`∃ c ∈ C, c none ≠ 0`) equals `extendedCodeOfDefiningSet F α D`, where `D` is
`extendedDefiningSet α C`. -/
theorem eq_extendedCodeOfDefiningSet_of_isExtendedCyclicCode [Field F] [Field E] [Algebra F E]
    [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (C : TauCeti.LinearCode F (Option (ZMod n)))
    (hC : IsExtendedCyclicCode C) (hnone : ∃ c ∈ C, c none ≠ 0) (D : Finset (ZMod n))
    (hD : (D : Set (ZMod n)) = extendedDefiningSet α C) :
    C = extendedCodeOfDefiningSet F α D := by
  let Cstar := C.map (LinearMap.funLeft F F some)
  have h0 : (0 : ZMod n) ∈ D := by
    rw [← Finset.mem_coe, hD]
    exact zero_mem_extendedDefiningSet_of_isExtendedCyclicCode α hC
  have hC_pe : C = TauCeti.parityExtension Cstar :=
    eq_parityExtension_punctured_of_isExtendedCyclicCode hC
  have hCstar_cyc : TauCeti.IsCyclicCode (TauCeti.reindex Cstar (ZMod.finEquiv n).toEquiv) :=
    isCyclicCode_punctured_of_isExtendedCyclicCode hC
  have h0_not : (0 : ZMod n) ∉ cyclicDefiningSet α Cstar := by
    intro h0_mem
    obtain ⟨c, hc, hcn⟩ := hnone
    have hsum_some : evalCyclicWord (α ^ (0 : ZMod n).val) (c ∘ some) = 0 :=
      (mem_cyclicDefiningSet_iff.mp h0_mem) (c ∘ some) (Submodule.mem_map.mpr ⟨c, hc, rfl⟩)
    rw [ZMod.val_zero, pow_zero, evalCyclicWord_def] at hsum_some
    simp only [one_pow, mul_one, ← map_sum] at hsum_some
    have hsum_zero : ∑ i : ZMod n, c (some i) = 0 :=
      (algebraMap F E).injective (hsum_some.trans (map_zero _).symm)
    have htot := (isExtendedCyclicCode_iff.mp hC).2 c hc
    rw [Fintype.sum_option, hsum_zero, add_zero] at htot
    exact hcn htot
  have hDerase : ((D.erase 0 : Finset (ZMod n)) : Set (ZMod n)) = cyclicDefiningSet α Cstar := by
    ext s
    rw [Finset.mem_coe, Finset.mem_erase, ← Finset.mem_coe, hD]
    by_cases hs : s = 0
    · subst hs
      simp [h0_not]
    · rw [hC_pe, mem_extendedDefiningSet_parityExtension_iff_of_ne_zero α Cstar hs]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hs, h⟩⟩
  rw [hC_pe, eq_cyclicCodeOfDefiningSet_of_isCyclicCode hα Cstar hCstar_cyc (D.erase 0) hDerase,
    extendedCodeOfDefiningSet_eq_parityExtension α h0]

/-- Two extended cyclic codes with non-identically-zero parity coordinate and the same
`extendedDefiningSet` are equal. -/
theorem eq_of_extendedDefiningSet_eq_of_isExtendedCyclicCode [Field F] [Field E] [Algebra F E]
    [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {C₁ C₂ : TauCeti.LinearCode F (Option (ZMod n))}
    (hC₁ : IsExtendedCyclicCode C₁) (hC₂ : IsExtendedCyclicCode C₂)
    (hnone₁ : ∃ c ∈ C₁, c none ≠ 0) (hnone₂ : ∃ c ∈ C₂, c none ≠ 0)
    (heq : extendedDefiningSet α C₁ = extendedDefiningSet α C₂) :
    C₁ = C₂ := by
  classical
  let D : Finset (ZMod n) := Finset.univ.filter (fun a : ZMod n ↦ a ∈ extendedDefiningSet α C₁)
  have hD₁ : (D : Set (ZMod n)) = extendedDefiningSet α C₁ := by ext a; simp [D]
  have hD₂ : (D : Set (ZMod n)) = extendedDefiningSet α C₂ := hD₁.trans heq
  rw [eq_extendedCodeOfDefiningSet_of_isExtendedCyclicCode hα C₁ hC₁ hnone₁ D hD₁,
    eq_extendedCodeOfDefiningSet_of_isExtendedCyclicCode hα C₂ hC₂ hnone₂ D hD₂]

/-- Two affine-invariant codes with non-identically-zero parity coordinate and the same
`extendedDefiningSet` are equal. -/
theorem eq_of_extendedDefiningSet_eq_of_isAffineInvariantCode [Field F] [Field E] [Algebra F E]
    [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (enumG : Option (ZMod n) ≃ E)
    {C₁ C₂ : TauCeti.LinearCode F (Option (ZMod n))}
    (hC₁ : IsAffineInvariantCode enumG C₁) (hC₂ : IsAffineInvariantCode enumG C₂)
    (hnone₁ : ∃ c ∈ C₁, c none ≠ 0) (hnone₂ : ∃ c ∈ C₂, c none ≠ 0)
    (heq : extendedDefiningSet α C₁ = extendedDefiningSet α C₂) :
    C₁ = C₂ :=
  eq_of_extendedDefiningSet_eq_of_isExtendedCyclicCode hα hC₁.isExtendedCyclicCode
    hC₂.isExtendedCyclicCode hnone₁ hnone₂ heq

/-- The full extended defining set on `Fin (n + 1)` ($\{0, \dots, n\}$, including $s = n$ where
$\phi_n(b X^0 + \sum a_i X^{\alpha^i}) = \sum a_i$). -/
def extendedFullDefiningSet [Field F] [Field E] [Algebra F E] [NeZero n] (α : E)
    (C : TauCeti.LinearCode F (Option (ZMod n))) : Set (Fin (n + 1)) :=
  {s : Fin (n + 1) | ∀ c ∈ C, evalExtendedWord α s.val c = 0}

@[simp, grind =]
theorem mem_extendedFullDefiningSet_iff [Field F] [Field E] [Algebra F E] [NeZero n] {α : E}
    {C : TauCeti.LinearCode F (Option (ZMod n))} {s : Fin (n + 1)} :
    s ∈ extendedFullDefiningSet α C ↔ ∀ c ∈ C, evalExtendedWord α s.val c = 0 := by
  rw [extendedFullDefiningSet]; rfl

/-- Unconditional uniqueness on `{0, ..., n}` (`Fin (n + 1)`): any two extended cyclic codes
with the same `extendedFullDefiningSet` are equal, without excluding codes where $0 \in
D(\mathcal{C}^*)$. -/
theorem eq_of_extendedFullDefiningSet_eq_of_isExtendedCyclicCode [Field F] [Field E] [Algebra F E]
    [NeZero n] {α : E} (hα : IsPrimitiveRoot α n)
    {C₁ C₂ : TauCeti.LinearCode F (Option (ZMod n))}
    (hC₁ : IsExtendedCyclicCode C₁) (hC₂ : IsExtendedCyclicCode C₂)
    (heq : extendedFullDefiningSet α C₁ = extendedFullDefiningSet α C₂) :
    C₁ = C₂ := by
  classical
  let C₁star := C₁.map (LinearMap.funLeft F F some)
  let C₂star := C₂.map (LinearMap.funLeft F F some)
  have hpe₁ : C₁ = TauCeti.parityExtension C₁star :=
    eq_parityExtension_punctured_of_isExtendedCyclicCode hC₁
  have hpe₂ : C₂ = TauCeti.parityExtension C₂star :=
    eq_parityExtension_punctured_of_isExtendedCyclicCode hC₂
  have hcyc₁ : TauCeti.IsCyclicCode (TauCeti.reindex C₁star (ZMod.finEquiv n).toEquiv) :=
    isCyclicCode_punctured_of_isExtendedCyclicCode hC₁
  have hcyc₂ : TauCeti.IsCyclicCode (TauCeti.reindex C₂star (ZMod.finEquiv n).toEquiv) :=
    isCyclicCode_punctured_of_isExtendedCyclicCode hC₂
  have hlast : ∀ (C : TauCeti.LinearCode F (Option (ZMod n))) (hC : IsExtendedCyclicCode C),
      Fin.last n ∈ extendedFullDefiningSet α C ↔
        (0 : ZMod n) ∈ cyclicDefiningSet α (C.map (LinearMap.funLeft F F some)) := by
    intro C hC
    have hpe : C = TauCeti.parityExtension (C.map (LinearMap.funLeft F F some)) :=
      eq_parityExtension_punctured_of_isExtendedCyclicCode hC
    rw [mem_extendedFullDefiningSet_iff, mem_cyclicDefiningSet_iff]
    simp only [Fin.val_last, evalExtendedWord_of_pos α (NeZero.pos n), hα.pow_eq_one,
      ZMod.val_zero, pow_zero]
    constructor
    · rintro h _ ⟨c, hc, rfl⟩
      exact h c hc
    · intro h c hc
      exact h (c ∘ some) (Submodule.mem_map.mpr ⟨c, hc, rfl⟩)
  have hdef_eq : cyclicDefiningSet α C₁star = cyclicDefiningSet α C₂star := by
    ext s
    by_cases hs : s = 0
    · subst hs
      rw [← hlast C₁ hC₁, ← hlast C₂ hC₂, heq]
    · have hs_lt : s.val < n + 1 := Nat.lt_succ_of_lt s.val_lt
      let s' : Fin (n + 1) := ⟨s.val, hs_lt⟩
      have hmem : ∀ (C : TauCeti.LinearCode F (Option (ZMod n))) (hC : IsExtendedCyclicCode C),
          s ∈ cyclicDefiningSet α (C.map (LinearMap.funLeft F F some)) ↔
            s' ∈ extendedFullDefiningSet α C := by
        intro C hC
        have hpe : C = TauCeti.parityExtension (C.map (LinearMap.funLeft F F some)) :=
          eq_parityExtension_punctured_of_isExtendedCyclicCode hC
        rw [← mem_extendedDefiningSet_parityExtension_iff_of_ne_zero α _ hs, ← hpe]
        rfl
      rw [hmem C₁ hC₁, hmem C₂ hC₂, heq]
  rw [hpe₁, hpe₂, eq_of_cyclicDefiningSet_eq hα hcyc₁ hcyc₂ hdef_eq]

/-- Unconditional uniqueness on `{0, ..., n}` for affine-invariant codes. -/
theorem eq_of_extendedFullDefiningSet_eq_of_isAffineInvariantCode [Field F] [Field E] [Algebra F E]
    [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (enumG : Option (ZMod n) ≃ E)
    {C₁ C₂ : TauCeti.LinearCode F (Option (ZMod n))}
    (hC₁ : IsAffineInvariantCode enumG C₁) (hC₂ : IsAffineInvariantCode enumG C₂)
    (heq : extendedFullDefiningSet α C₁ = extendedFullDefiningSet α C₂) :
    C₁ = C₂ :=
  eq_of_extendedFullDefiningSet_eq_of_isExtendedCyclicCode hα hC₁.isExtendedCyclicCode
    hC₂.isExtendedCyclicCode heq

end ExtendedAndAffineCodes

end Papers.arxiv_2401_16911
