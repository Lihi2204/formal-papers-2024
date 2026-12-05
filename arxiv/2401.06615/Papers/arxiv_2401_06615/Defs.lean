module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, W. Stephen Wilson, "The
   cohomology of the connective spectra for {K}-theory revisited", arXiv:2401.06615,
   https://arxiv.org/abs/2401.06615. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.CharacteristicClass.SymmetricSteenrod
public import PaperLib.AlgebraicTopology.SteenrodAlgebra.SerreCartanBasis
public import PaperLib.Data.Nat.Popcount

/-!
# Shared Definitions and API for Davis–Wilson (2024)

Shared Hopf quotient modules, Cartan–Serre head and excess filtrations, Davis–Wilson basis
predicates for $H^*(bo) = \mathcal{A}//\mathcal{A}_1$ and $H^*(bu) = \mathcal{A}//E_1$, and
elementary symmetric / Thom module API for the formalization of
Donald M. Davis and W. Stephen Wilson,
*The cohomology of the connective spectra for K-theory revisited* (`arXiv:2401.06615`).

## Main declarations

- **Hopf quotients & filtrations**: `headLe`, `excessLe`, `anQuot`, `a1Quot`, `e1Quot`,
  `headLeIn`, `excessLeIn`.
- **Basis index predicates**: `isPowTwoAddOne`, `boBasisPred`, `buBasisPred`,
  `boBasisPred_append_two`, `buBasisPred_cases`.
- **Symmetric Stiefel–Whitney & Thom API**: `symmW`, `symmToMv`, `symmWWord`, `thomWord`,
  `symmSteenrodSq_symmW`, `symmSteenrodSq_symmW_gt`.

## Source correspondence

`final.tex` (`arXiv:2401.06615`, NYJM 30 (2024), 513–520):
- Section 1: `anQuot`, `a1Quot`, `e1Quot`, `headLe`, `boBasisPred`,
  `buBasisPred`, `headLeIn`.
- Section 2 (`final.tex:432–449`): `symmW`, `symmToMv`, `symmWWord`, `thomWord`.
- Section 4 (`final.tex:757`): `excessLe`, `excessLeIn`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06615

open AlgebraicTopology PaperLib.AlgebraicTopology MvPolynomial DirectSum

/-! ### Characteristic-2 Helpers and Steenrod Hopf Quotients -/

/-- Any `ZMod 2`-module satisfies `x + x = 0`. -/
lemma zmod2_add_self {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul, show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

/-- In any `ZMod 2`-module, `x + y = 0` implies `x = y`. -/
lemma zmod2_eq_of_add_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] {x y : M}
    (h : x + y = 0) : x = y := by
  rw [← add_zero x, ← zmod2_add_self y, ← add_assoc, h, zero_add]

/-- The Cartan–Serre head-bounded submodule $T_b \subseteq \mathcal{A}$. -/
abbrev headLe (b : ℕ) : Submodule (ZMod 2) ModTwoSteenrodAlgebra :=
  steenrodHeadLeSubmodule b

/-- The Cartan–Serre excess-bounded submodule $E_r \subseteq \mathcal{A}$. -/
abbrev excessLe (r : ℕ) : Submodule (ZMod 2) ModTwoSteenrodAlgebra :=
  steenrodExcessLeSubmodule r

/-- The left Hopf quotient $\mathcal{A}//\mathcal{A}_n$. -/
abbrev anQuot (n : ℕ) : Type :=
  SteenrodHopfQuotient (steenrodSubalgAn n)

/-- The cohomology module $H^*(bo) = \mathcal{A}//\mathcal{A}_1$. -/
abbrev a1Quot : Type :=
  anQuot 1

/-- The cohomology module $H^*(bu) = \mathcal{A}//E_1$. -/
abbrev e1Quot : Type :=
  SteenrodHopfQuotient steenrodSubalgE1

/-- Image of `headLe b` in the Hopf quotient $\mathcal{A}//B$. -/
def headLeIn (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) (b : ℕ) :
    Submodule (ZMod 2) (SteenrodHopfQuotient B) :=
  (headLe b).map ((steenrodHopfQuotMap B).restrictScalars (ZMod 2))

/-- Definitional equation for `headLeIn`. -/
lemma headLeIn_def (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) (b : ℕ) :
    headLeIn B b = (headLe b).map ((steenrodHopfQuotMap B).restrictScalars (ZMod 2)) := by
  rw [headLeIn]

/-- Membership characterization for `headLeIn B b`. -/
@[simp, grind =]
theorem mem_headLeIn_iff {B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra} {b : ℕ}
    {x : SteenrodHopfQuotient B} :
    x ∈ headLeIn B b ↔ ∃ y ∈ headLe b, steenrodHopfQuotMap B y = x := by
  rw [headLeIn_def]
  exact Submodule.mem_map

/-- Image of a `headLe b` element under `steenrodHopfQuotMap B` lies in `headLeIn B b`. -/
theorem steenrodHopfQuotMap_mem_headLeIn {B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra} {b : ℕ}
    {y : ModTwoSteenrodAlgebra} (hy : y ∈ headLe b) :
    steenrodHopfQuotMap B y ∈ headLeIn B b :=
  mem_headLeIn_iff.mpr ⟨y, hy, rfl⟩

/-- Monotonicity of `headLeIn B`. -/
theorem headLeIn_mono {B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra} {b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) : headLeIn B b₁ ≤ headLeIn B b₂ := by
  rw [headLeIn_def, headLeIn_def]
  exact Submodule.map_mono (steenrodHeadLeSubmodule_mono hb)

/-- `1 ∈ headLe b` for every `b : ℕ`. -/
theorem one_mem_headLe (b : ℕ) : (1 : ModTwoSteenrodAlgebra) ∈ headLe b := by
  rw [← steenrodWord_nil]
  exact steenrodWord_mem_steenrodHeadLeSubmodule (isAdmissibleMultiIndex_nil 2) (by simp)

/-- For `a ≤ b`, `steenrodSqGen a ∈ headLe b`. -/
theorem steenrodSqGen_mem_headLe {a b : ℕ} (ha : a ≤ b) : steenrodSqGen a ∈ headLe b := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · rw [steenrodSqGen_zero]; exact one_mem_headLe b
  · rw [← steenrodWord_singleton]
    exact steenrodWord_mem_steenrodHeadLeSubmodule
      ((isAdmissibleMultiIndex_singleton_iff 2 a).mpr ⟨hpos, isAdmissibleMod_two a⟩)
      (by simpa using ha)

/-- Image of `excessLe r` in the Hopf quotient $\mathcal{A}//B$. -/
def excessLeIn (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) (r : ℕ) :
    Submodule (ZMod 2) (SteenrodHopfQuotient B) :=
  (excessLe r).map ((steenrodHopfQuotMap B).restrictScalars (ZMod 2))

/-- Definitional equation for `excessLeIn`. -/
lemma excessLeIn_def (B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra) (r : ℕ) :
    excessLeIn B r = (excessLe r).map ((steenrodHopfQuotMap B).restrictScalars (ZMod 2)) := by
  rw [excessLeIn]

/-- Membership characterization for `excessLeIn B r`. -/
@[simp, grind =]
theorem mem_excessLeIn_iff {B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra} {r : ℕ}
    {x : SteenrodHopfQuotient B} :
    x ∈ excessLeIn B r ↔ ∃ y ∈ excessLe r, steenrodHopfQuotMap B y = x := by
  rw [excessLeIn_def]
  exact Submodule.mem_map

/-- Image of an `excessLe r` element under `steenrodHopfQuotMap B` lies in `excessLeIn B r`. -/
theorem steenrodHopfQuotMap_mem_excessLeIn {B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra} {r : ℕ}
    {y : ModTwoSteenrodAlgebra} (hy : y ∈ excessLe r) :
    steenrodHopfQuotMap B y ∈ excessLeIn B r :=
  mem_excessLeIn_iff.mpr ⟨y, hy, rfl⟩

/-- Monotonicity of `excessLeIn B`. -/
theorem excessLeIn_mono {B : Subalgebra (ZMod 2) ModTwoSteenrodAlgebra} {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : excessLeIn B r₁ ≤ excessLeIn B r₂ := by
  rw [excessLeIn_def, excessLeIn_def]
  exact Submodule.map_mono (steenrodExcessLeSubmodule_mono hr)

/-- Right multiplication by $\mathrm{Sq}^{2^k}$ ($k \le n$) vanishes in
$\mathcal{A}//\mathcal{A}_n$. -/
theorem steenrodHopfQuotMap_mul_two_pow_eq_zero {k n : ℕ} (hk : k ≤ n)
    (θ : ModTwoSteenrodAlgebra) :
    steenrodHopfQuotMap (steenrodSubalgAn n) (θ * steenrodSqGen (2 ^ k)) = 0 :=
  steenrodHopfQuotMap_mul_eq_zero θ (steenrodSqGen_two_pow_mem_an hk)
    (steenrodSqGen_two_pow_mem_augmentationIdeal k)

/-- In $\mathcal{A}//\mathcal{A}_n$, $\mathrm{Sq}^{2^k} = 0$ for all $k \le n$. -/
@[simp]
theorem steenrodHopfQuotMap_two_pow_eq_zero {k n : ℕ} (hk : k ≤ n) :
    steenrodHopfQuotMap (steenrodSubalgAn n) (steenrodSqGen (2 ^ k)) = 0 := by
  simpa only [one_mul] using steenrodHopfQuotMap_mul_two_pow_eq_zero hk 1

/-- In $\mathcal{A}//\mathcal{A}_1$, $\mathrm{Sq}^3 = \mathrm{Sq}^1 \mathrm{Sq}^2 = 0$. -/
@[simp]
theorem steenrodHopfQuotMap_a1_three_eq_zero :
    steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodSqGen 3) = 0 := by
  rw [← sq1_mul_sq2_eq_sq3_of_adem satisfiesAdemRelations_steenrodSqGen]
  simpa using steenrodHopfQuotMap_mul_two_pow_eq_zero (k := 1) (n := 1) le_rfl (steenrodSqGen 1)

/-! ### Davis–Wilson Basis Predicates for $H^*(bo)$ and $H^*(bu)$ -/

/-- Predicate asserting that $i = 2^n + 1$ for some $n \ge 1$. -/
def isPowTwoAddOne (i : ℕ) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ i = 2 ^ n + 1

/-- Definitional unfolding of `isPowTwoAddOne`. -/
lemma isPowTwoAddOne_iff {i : ℕ} :
    isPowTwoAddOne i ↔ ∃ n : ℕ, 1 ≤ n ∧ i = 2 ^ n + 1 := by
  rw [isPowTwoAddOne]

/-- Bounded characterization of `isPowTwoAddOne` for decidability. -/
lemma isPowTwoAddOne_iff_mem_Icc {i : ℕ} :
    isPowTwoAddOne i ↔ ∃ n ∈ Finset.Icc 1 i, i = 2 ^ n + 1 := by
  rw [isPowTwoAddOne_iff]
  refine ⟨fun ⟨n, hn1, hne⟩ ↦ ⟨n, Finset.mem_Icc.mpr ⟨hn1, ?_⟩, hne⟩,
    fun ⟨n, hn, hne⟩ ↦ ⟨n, (Finset.mem_Icc.mp hn).1, hne⟩⟩
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  omega

/-- Decidable predicate instance for `isPowTwoAddOne`. -/
instance instDecidablePredIsPowTwoAddOne : DecidablePred isPowTwoAddOne := fun i ↦
  decidable_of_iff' _ (@isPowTwoAddOne_iff_mem_Icc i)

/-- Characterization of `isPowTwoAddOne i` via `Nat.popcount`: $i = 2^n + 1$ ($n \ge 1$) iff
$3 \le i$ and $(i - 1).\mathrm{popcount} = 1$. -/
theorem isPowTwoAddOne_iff_popcount {i : ℕ} :
    isPowTwoAddOne i ↔ 3 ≤ i ∧ (i - 1).popcount = 1 := by
  rw [isPowTwoAddOne_iff]
  refine ⟨fun ⟨n, hn, hi⟩ ↦ ⟨?_, ?_⟩, fun ⟨hi3, hpop⟩ ↦ ?_⟩
  · have h2 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  · rw [hi, Nat.add_sub_cancel, Nat.popcount_two_pow]
  · obtain ⟨n, hn⟩ := Nat.popcount_eq_one_iff.mp hpop
    refine ⟨n, ?_, by omega⟩
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    omega

/-- Davis–Wilson basis predicate for $H^*(bo) = \mathcal{A}//\mathcal{A}_1$: $I$ is admissible,
contains no entry $2^n + 1$ ($n \ge 1$), and its final entry (if nonempty) is $\ge 4$. -/
def boBasisPred (I : AdmissibleSqIndex) : Prop :=
  (∀ i ∈ I.1, ¬ isPowTwoAddOne i) ∧ ∀ i ∈ I.1.getLast?, 4 ≤ i

/-- Definitional unfolding of `boBasisPred`. -/
@[simp, grind =]
lemma boBasisPred_iff {I : AdmissibleSqIndex} :
    boBasisPred I ↔ (∀ i ∈ I.1, ¬ isPowTwoAddOne i) ∧ ∀ i ∈ I.1.getLast?, 4 ≤ i := by
  rw [boBasisPred]

/-- Decidable predicate for `boBasisPred`. -/
instance instDecidablePredBoBasisPred : DecidablePred boBasisPred := fun I ↦
  decidable_of_iff' _ (@boBasisPred_iff I)

/-- Davis–Wilson basis predicate for $H^*(bu) = \mathcal{A}//E_1$: $I$ is admissible,
contains no entry $2^n + 1$ ($n \ge 1$), and its final entry (if nonempty) is $\ge 2$. -/
def buBasisPred (I : AdmissibleSqIndex) : Prop :=
  (∀ i ∈ I.1, ¬ isPowTwoAddOne i) ∧ ∀ i ∈ I.1.getLast?, 2 ≤ i

/-- Definitional unfolding of `buBasisPred`. -/
@[simp, grind =]
lemma buBasisPred_iff {I : AdmissibleSqIndex} :
    buBasisPred I ↔ (∀ i ∈ I.1, ¬ isPowTwoAddOne i) ∧ ∀ i ∈ I.1.getLast?, 2 ≤ i := by
  rw [buBasisPred]

/-- Decidable predicate for `buBasisPred`. -/
instance instDecidablePredBuBasisPred : DecidablePred buBasisPred := fun I ↦
  decidable_of_iff' _ (@buBasisPred_iff I)

/-- The empty index `[]` (representing `1`) satisfies `boBasisPred`. -/
theorem boBasisPred_nil : boBasisPred ⟨[], isAdmissibleMultiIndex_nil 2⟩ := by
  simp

/-- The empty index `[]` (representing `1`) satisfies `buBasisPred`. -/
theorem buBasisPred_nil : buBasisPred ⟨[], isAdmissibleMultiIndex_nil 2⟩ := by
  simp

/-- Every `boBasisPred` index satisfies `buBasisPred`. -/
theorem boBasisPred.to_buBasisPred {I : AdmissibleSqIndex} (hI : boBasisPred I) :
    buBasisPred I := by
  rw [boBasisPred_iff] at hI
  rw [buBasisPred_iff]
  exact ⟨hI.1, fun i hi ↦ le_trans (by decide : 2 ≤ 4) (hI.2 i hi)⟩

/-- In an admissible list, all entries are at least as large as the final entry. -/
theorem le_of_mem_of_getLast?_admissible {I : List ℕ} (hI : IsAdmissibleMultiIndex 2 I)
    {x l : ℕ} (hx : x ∈ I) (hl : l ∈ I.getLast?) : l ≤ x := by
  induction I generalizing x with
  | nil => simp at hx
  | cons a I' ih =>
    rcases I' with _ | ⟨b, I''⟩
    · simp only [List.mem_singleton] at hx
      simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hl
      omega
    · obtain ⟨_, _, hstep, hadm⟩ := (isAdmissibleMultiIndex_cons_cons_iff 2 a b I'').mp hI
      rw [isAdmissibleStep_iff] at hstep
      have hl' : l ∈ (b :: I'').getLast? := by
        simpa [List.getLast?_cons_cons] using hl
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hlb := ih hadm (List.mem_cons_self (a := b) (l := I'')) hl'
        omega
      · exact ih hadm hx' hl'

/-- Adjoining `2` on the right of a `boBasisPred` multi-index produces an admissible multi-index
satisfying `buBasisPred`. -/
theorem isAdmissible_append_two_of_boBasisPred {I : AdmissibleSqIndex} (hI : boBasisPred I) :
    IsAdmissibleMultiIndex 2 (I.1 ++ [2]) := by
  rw [boBasisPred_iff] at hI
  have hpos1 := ((isAdmissibleMultiIndex_iff 2 I.1).mp I.2).1
  have hchain1 := ((isAdmissibleMultiIndex_iff 2 I.1).mp I.2).2.1
  rw [isAdmissibleMultiIndex_iff]
  refine ⟨?_, ?_, fun _ _ ↦ isAdmissibleMod_two _⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hpos1 x hx1
    · simp only [List.mem_singleton] at hx2
      omega
  · rw [List.isChain_append]
    refine ⟨hchain1, List.IsChain.singleton 2, fun a ha b hb ↦ ?_⟩
    rw [Option.mem_def] at ha hb
    have h4 : 4 ≤ a := hI.2 a ha
    have hb2 : b = 2 := by simpa [eq_comm] using hb
    rw [hb2, isAdmissibleStep_iff]
    omega

/-- Bundled `I.1 ++ [2]` as an `AdmissibleSqIndex` when `boBasisPred I`. -/
def appendTwoAdmissible {I : AdmissibleSqIndex} (hI : boBasisPred I) : AdmissibleSqIndex :=
  ⟨I.1 ++ [2], isAdmissible_append_two_of_boBasisPred hI⟩

/-- Unfolding `appendTwoAdmissible`. -/
@[simp, grind =]
theorem appendTwoAdmissible_val {I : AdmissibleSqIndex} (hI : boBasisPred I) :
    (appendTwoAdmissible hI).1 = I.1 ++ [2] := by
  rw [appendTwoAdmissible]

/-- `appendTwoAdmissible hI` satisfies `buBasisPred`. -/
theorem buBasisPred_appendTwoAdmissible {I : AdmissibleSqIndex} (hI : boBasisPred I) :
    buBasisPred (appendTwoAdmissible hI) := by
  rw [buBasisPred_iff]
  rw [boBasisPred_iff] at hI
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [appendTwoAdmissible_val, List.mem_append] at hi
    rcases hi with hi1 | hi2
    · exact hI.1 i hi1
    · simp only [List.mem_singleton] at hi2
      subst hi2
      rw [isPowTwoAddOne_iff]
      intro ⟨n, hn, hn2⟩
      have h2 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
      omega
  · intro i hi
    have hi2 : i = 2 := by
      rw [appendTwoAdmissible_val, List.getLast?_append_of_ne_nil _ (by simp),
        List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hi
      exact hi.symm
    omega

/-- Dichotomy for `buBasisPred`: either `boBasisPred I`, or `I = J ++ [2]` for a unique
`boBasisPred J`. -/
theorem buBasisPred_cases {I : AdmissibleSqIndex} (hI : buBasisPred I) :
    boBasisPred I ∨ ∃ J : AdmissibleSqIndex, boBasisPred J ∧ I.1 = J.1 ++ [2] := by
  rw [buBasisPred_iff] at hI
  by_cases hbo : boBasisPred I
  · exact Or.inl hbo
  · right
    rcases hlst : I.1.getLast? with _ | l
    · exact (hbo (boBasisPred_iff.mpr ⟨hI.1, fun i hi ↦ by simp [hlst] at hi⟩)).elim
    · have hlmem : l ∈ I.1.getLast? := by rw [hlst]; rfl
      have hl2 : 2 ≤ l := hI.2 l hlmem
      have hnot4 : ¬ 4 ≤ l := by
        intro hl4
        apply hbo
        rw [boBasisPred_iff]
        refine ⟨hI.1, fun i hi ↦ ?_⟩
        rw [hlst, Option.mem_def, Option.some.injEq] at hi
        omega
      have hlne3 : l ≠ 3 := by
        intro hl3
        apply hI.1 l (List.mem_of_getLast? hlmem)
        exact isPowTwoAddOne_iff.mpr ⟨1, le_rfl, by omega⟩
      have hl_eq_2 : l = 2 := by omega
      have hne : I.1 ≠ [] := by intro hnil; simp [hnil] at hlst
      have hdrop : I.1 = I.1.dropLast ++ [2] := by
        have h := List.dropLast_append_getLast hne
        have hlast : I.1.getLast hne = 2 := by
          rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hne, hlst, hl_eq_2]
        simpa [hlast] using h.symm
      have hpos := ((isAdmissibleMultiIndex_iff 2 I.1).mp I.2).1
      have hchain := ((isAdmissibleMultiIndex_iff 2 I.1).mp I.2).2.1
      have hAdmJ : IsAdmissibleMultiIndex 2 I.1.dropLast := by
        rw [isAdmissibleMultiIndex_iff]
        refine ⟨fun x hx ↦ hpos x (List.dropLast_subset _ hx), ?_,
          fun _ _ ↦ isAdmissibleMod_two _⟩
        rw [hdrop, List.isChain_append] at hchain
        exact hchain.1
      refine ⟨⟨I.1.dropLast, hAdmJ⟩,
        boBasisPred_iff.mpr ⟨fun i hi ↦ hI.1 i (List.dropLast_subset _ hi), ?_⟩, hdrop⟩
      intro i hi
      rw [hdrop, List.isChain_append] at hchain
      have hstep := hchain.2.2 i hi 2 rfl
      rw [isAdmissibleStep_iff] at hstep
      omega

/-! ### Elementary Symmetric Generators `symmW` and Thom Module API -/

/-- The $j$-th Stiefel–Whitney generator $w_j = e_j \in \Lambda_{\mathbb{F}_2}^j \subseteq
\Lambda_{\mathbb{F}_2}$. -/
def symmW (j : ℕ) : TauCeti.SymmetricFunction (ZMod 2) :=
  DirectSum.of _ j (TauCeti.stableEsymm (ZMod 2) j)

/-- Definitional unfolding of `symmW`. -/
lemma symmW_def (j : ℕ) :
    symmW j = DirectSum.of _ j (TauCeti.stableEsymm (ZMod 2) j) := by
  rw [symmW]

/-- In degree $0$, $w_0 = 1$. -/
@[simp, grind =]
theorem symmW_zero : symmW 0 = 1 := by
  rw [symmW_def, TauCeti.stableEsymm_zero, ← TauCeti.gOne_one_stableSymmetricSubmodule]
  rfl

/-- Canonical isomorphism $\Lambda_{\mathbb{F}_2} \simeq_{\mathbb{F}_2} \mathbb{F}_2[X_0, X_1,
\dots]$ sending $w_{r+1}$ to $X_r$. -/
def symmToMv : TauCeti.SymmetricFunction (ZMod 2) ≃ₐ[ZMod 2] MvPolynomial ℕ (ZMod 2) :=
  (TauCeti.SymmetricFunction.esymmAlgEquiv (ZMod 2)).symm

/-- `symmToMv` maps $w_{r+1}$ to $X_r$. -/
@[simp, grind =]
theorem symmToMv_symmW_succ (r : ℕ) : symmToMv (symmW (r + 1)) = MvPolynomial.X r := by
  rw [symmToMv, symmW_def]
  exact TauCeti.SymmetricFunction.esymmAlgEquiv_symm_of_stableEsymm (ZMod 2) r

/-- For positive `j`, `symmToMv (symmW j) = MvPolynomial.X (j - 1)`. -/
theorem symmToMv_symmW_of_pos {j : ℕ} (hj : 0 < j) :
    symmToMv (symmW j) = MvPolynomial.X (j - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  exact symmToMv_symmW_succ r

/-- `symmToMv.symm` maps $X_r$ to $w_{r+1}$. -/
@[simp, grind =]
theorem symmToMv_symm_X (r : ℕ) : symmToMv.symm (MvPolynomial.X r) = symmW (r + 1) := by
  rw [symmToMv, AlgEquiv.symm_symm, TauCeti.SymmetricFunction.esymmAlgEquiv_apply,
    TauCeti.SymmetricFunction.esymmAlgHom_X, symmW_def]

/-- Product of Stiefel–Whitney classes $w_I = w_{i_1} \cdots w_{i_k}$. -/
def symmWWord (I : List ℕ) : TauCeti.SymmetricFunction (ZMod 2) :=
  (I.map symmW).prod

/-- Definitional unfolding of `symmWWord`. -/
lemma symmWWord_def (I : List ℕ) : symmWWord I = (I.map symmW).prod := by
  rw [symmWWord]

/-- `symmWWord [] = 1`. -/
@[simp, grind =]
theorem symmWWord_nil : symmWWord [] = 1 := by
  rw [symmWWord_def, List.map_nil, List.prod_nil]

/-- `symmWWord (a :: I') = symmW a * symmWWord I'`. -/
@[simp, grind =]
theorem symmWWord_cons (a : ℕ) (I' : List ℕ) :
    symmWWord (a :: I') = symmW a * symmWWord I' := by
  rw [symmWWord_def, List.map_cons, List.prod_cons, symmWWord_def]

/-- `symmWWord (I ++ J) = symmWWord I * symmWWord J`. -/
@[simp, grind =]
theorem symmWWord_append (I J : List ℕ) :
    symmWWord (I ++ J) = symmWWord I * symmWWord J := by
  simp [symmWWord_def]

/-- Wu's formula restated in terms of `symmW`: for $1 \le j$ and $k \le j$,
$\mathrm{Sq}^k(w_j) = \sum_{t=0}^k c_{\mathrm{Wu}}(j, k, t)\, w_{k-t} w_{j+t}$. -/
theorem symmSteenrodSq_symmW {j k : ℕ} (hj : 1 ≤ j) (hkj : k ≤ j) :
    symmSteenrodSq k (symmW j) =
      ∑ t ∈ Finset.range (k + 1), wuBinom j k t • (symmW (k - t) * symmW (j + t)) := by
  simp only [symmW_def]
  exact symmSteenrodSq_stableEsymm hj hkj

/-- Unstability on `symmW`: $\mathrm{Sq}^k(w_j) = 0$ for $k > j$. -/
theorem symmSteenrodSq_symmW_gt {j k : ℕ} (hgt : j < k) :
    symmSteenrodSq k (symmW j) = 0 := by
  rw [symmW_def]
  exact symmSteenrodSq_of_gt _ hgt

/-- Self-square on `symmW`: $\mathrm{Sq}^j(w_j) = w_j^2$. -/
theorem symmSteenrodSq_symmW_self (j : ℕ) :
    symmSteenrodSq j (symmW j) = symmW j * symmW j := by
  rw [symmW_def]
  exact symmSteenrodSq_self j _

/-- Steenrod action of $\mathrm{Sq}^1$ on $w_j$ ($j \ge 1$):
$\mathrm{Sq}^1(w_j) = w_1 w_j + (j - 1) w_{j+1}$ (mod $2$). -/
theorem symmSteenrodSq_one_symmW {j : ℕ} (hj : 1 ≤ j) :
    symmSteenrodSq 1 (symmW j) =
      symmW 1 * symmW j + (((j - 1 : ℕ) : ZMod 2) • symmW (j + 1)) := by
  rw [symmSteenrodSq_symmW hj hj, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [wuBinom_zero, one_smul, Nat.sub_zero, add_zero, wuBinom_of_pos _ _ Nat.one_pos,
    Nat.sub_self, symmW_zero, one_mul, Nat.choose_one_right]

/-- Action of a Steenrod word `I` on `u : SymmetricThom` via `thomModTwoSteenrodHom`. -/
def thomWord (I : List ℕ) (u : SymmetricThom) : SymmetricThom :=
  thomModTwoSteenrodHom (steenrodWord I) u

/-- Definitional unfolding of `thomWord`. -/
lemma thomWord_def (I : List ℕ) (u : SymmetricThom) :
    thomWord I u = thomModTwoSteenrodHom (steenrodWord I) u := by
  rw [thomWord]

/-- `thomModTwoSteenrodHom (steenrodSqGen a) u = thomSq a u`. -/
theorem thomModTwoSteenrodHom_sqGen (a : ℕ) (u : SymmetricThom) :
    thomModTwoSteenrodHom (steenrodSqGen a) u = thomSq a u := by
  rw [thomModTwoSteenrodHom_steenrodSqGen]

/-- `thomWord [] u = u`. -/
@[simp, grind =]
theorem thomWord_nil (u : SymmetricThom) : thomWord [] u = u := by
  rw [thomWord_def, steenrodWord_nil, map_one]
  rfl

/-- `thomWord (a :: I') u = thomSq a (thomWord I' u)`. -/
@[simp, grind =]
theorem thomWord_cons (a : ℕ) (I' : List ℕ) (u : SymmetricThom) :
    thomWord (a :: I') u = thomSq a (thomWord I' u) := by
  rw [thomWord_def, steenrodWord_cons, map_mul, mul_apply_eq_comp,
    thomModTwoSteenrodHom_sqGen, thomWord_def]

/-- `thomWord (I ++ J) u = thomWord I (thomWord J u)`. -/
@[simp, grind =]
theorem thomWord_append (I J : List ℕ) (u : SymmetricThom) :
    thomWord (I ++ J) u = thomWord I (thomWord J u) := by
  induction I with
  | nil => simp
  | cons a I' ih => simp [ih]

/-- `thomWord I` is additive in `u`. -/
theorem thomWord_add (I : List ℕ) (u v : SymmetricThom) :
    thomWord I (u + v) = thomWord I u + thomWord I v := by
  rw [thomWord_def, map_add, thomWord_def, thomWord_def]

/-- `thomWord I` commutes with `ZMod 2`-scalar multiplication. -/
theorem thomWord_smul (I : List ℕ) (c : ZMod 2) (u : SymmetricThom) :
    thomWord I (c • u) = c • thomWord I u := by
  rw [thomWord_def, map_smul, thomWord_def]

/-- `thomWord I 0 = 0`. -/
@[simp]
theorem thomWord_zero (I : List ℕ) : thomWord I 0 = 0 := by
  rw [thomWord_def, map_zero]

/-- `thomSq a thomClass = thomMul (symmW a) thomClass`. -/
theorem thomSq_thomClass_eq (a : ℕ) :
    thomSq a thomClass = thomMul (symmW a) thomClass := by
  rw [thomSq_thomClass, symmW_def]

/-- `thomSq a` distributes over `thomMul` using `symmSteenrodSq`. -/
theorem thomSq_thomMul_thomClass (a : ℕ) (f : TauCeti.SymmetricFunction (ZMod 2)) :
    thomSq a (thomMul f thomClass) =
      ∑ i ∈ Finset.range (a + 1),
        thomMul (symmW (a - i) * symmSteenrodSq i f) thomClass := by
  rw [thomSq_thomMul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [thomSq_thomClass_eq]
  apply SymmetricThom.ext
  simp only [toSymm_thomMul, toSymm_thomClass, mul_one]
  rw [mul_comm]

/-- `thomMul` respects multiplication in `SymmetricFunction (ZMod 2)`. -/
@[simp]
theorem thomMul_thomMul (f g : TauCeti.SymmetricFunction (ZMod 2)) (u : SymmetricThom) :
    thomMul f (thomMul g u) = thomMul (f * g) u := by
  apply SymmetricThom.ext
  simp [mul_assoc]

/-- `thomMul` respects sums in the coefficient ring. -/
theorem thomMul_sum {ι : Type*} (s : Finset ι) (f : ι → TauCeti.SymmetricFunction (ZMod 2))
    (u : SymmetricThom) :
    thomMul (∑ i ∈ s, f i) u = ∑ i ∈ s, thomMul (f i) u := by
  simp only [map_sum, LinearMap.sum_apply]

end Papers.arxiv_2401_06615
