module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.GRM.FirstOrder
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Section VI Examples: Table 1, Example 26, and Remark 27

Formalization of the first part of Section VI (`\label{examples}`, `main.tex` lines 508–548) of
José Joaquín Bernal, *"Generalized Reed-Muller codes: A new construction of information sets"*
(`arXiv:2401.16911v1`):

* **Table 1** (`\label{Tabla1order}`, `main.tex` lines 513–531) and **Erratum 3**: verification of
  the 15 valid decompositions for $q \in \{3, 5\}$ and $3 \le m \le 10$, disproof of the printed
  entry $(q, m, r_1, r_2) = (5, 8, 313, 1284)$ (`table1_five_eight_printed_false`:
  $313 \cdot 1284 \neq 5^8 - 1$), and its sharp repair $r_2 = 1248$ (`table1_five_eight_repaired`).
* **Example 26** (`main.tex` lines 536–544): $q = 3, m = 3, n = 26, r_1 = 13, r_2 = 2, a = 3$,
  $T^{-1}(\Gamma) = \{0, 2, 14\}$ for $R_3^*(4, 3)$ and $\{0, 1, \alpha^2, \alpha^{14}\}$ for
  $R_3(1, 3)$, plus primitive $26$-th root existence in `GaloisField 3 3`.
* **Remark 27** (`\label{obs1order}`, `main.tex` lines 546–548): equivalence between re-choosing
  $\alpha \mapsto \alpha^u$ and re-choosing $T$ on cyclic, punctured GRM, and full GRM codes and
  their check-position / information sets, upper bound by the number of isomorphisms $T$, and a
  concrete pair of distinct information sets in Example 26.

## Main declarations

* `Papers.«arxiv-2401.16911».exists_isPrimitiveRoot_galoisField`.
* `Papers.«arxiv-2401.16911».table1ValidRows`,
  `Papers.«arxiv-2401.16911».table1_valid_rows_suitable`,
  `Papers.«arxiv-2401.16911».table1_five_eight_printed_false`,
  `Papers.«arxiv-2401.16911».table1_five_eight_repaired`.
* `Papers.«arxiv-2401.16911».example26Equiv`,
  `Papers.«arxiv-2401.16911».isCheckPositions_puncturedGRMCode_example26`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_example26`,
  `Papers.«arxiv-2401.16911».exists_example26_grmCode_witness`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_example26_field`,
  `Papers.«arxiv-2401.16911».exists_example26_grmCode_field_witness`.
* `Papers.«arxiv-2401.16911».mulUnitAddEquiv`,
  `Papers.«arxiv-2401.16911».cyclicCodeOfDefiningSet_pow_unit`,
  `Papers.«arxiv-2401.16911».puncturedGRMCode_pow_unit`,
  `Papers.«arxiv-2401.16911».grmCode_pow_unit`,
  `Papers.«arxiv-2401.16911».isCheckPositions_pow_unit_iff`,
  `Papers.«arxiv-2401.16911».isCheckPositions_puncturedGRMCode_pow_unit_iff`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_pow_unit_iff`,
  `Papers.«arxiv-2401.16911».isInformationSet_grmCode_dual_pow_unit_iff`,
  `Papers.«arxiv-2401.16911».fieldExpEnum_pow_unit_image_preimage`,
  `Papers.«arxiv-2401.16911».ncard_range_le_card_addEquiv`,
  `Papers.«arxiv-2401.16911».example26_distinct_informationSets`.

## Source correspondence

* `main.tex`: Section VI (`\label{examples}`, lines 508–548),
  including Table 1 (`\label{Tabla1order}`), Example 26, and Remark 27 (`\label{obs1order}`).

## Formalization Notes

* In Table 1 (`main.tex` line 527), row $(q, m) = (5, 8)$ prints $(r_1, r_2) = (313, 1284)$,
  whereas $5^8 - 1 = 390624 = 313 \cdot 1248 \neq 313 \cdot 1284 = 401892$. Recorded in
  `README.md#formalization-notes` and proved via `table1_five_eight_printed_false` and
  `table1_five_eight_repaired`.
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

/-! ### 1. GaloisField primitive-root existence -/

section PrimitiveRootHelpers

/-- Every finite field `GaloisField p k` with `0 < k` admits a primitive `(p ^ k - 1)`-th root of
unity. -/
theorem exists_isPrimitiveRoot_galoisField (p : ℕ) [Fact (Nat.Prime p)] (k : ℕ) (hk : 0 < k) :
    ∃ α : GaloisField p k, IsPrimitiveRoot α (p ^ k - 1) := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField p k)ˣ)
  have hcardE : Nat.card (GaloisField p k) = p ^ k := GaloisField.card p k hk.ne'
  have hcardU : Nat.card (GaloisField p k)ˣ = p ^ k - 1 := by rw [Nat.card_units, hcardE]
  have hord : orderOf u = p ^ k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, hcardU]
  refine ⟨(u : GaloisField p k), (IsPrimitiveRoot.iff_def _ _).mpr ⟨?_, fun d hd ↦ ?_⟩⟩
  · have hu_pow : u ^ (p ^ k - 1) = 1 := by rw [← hord, pow_orderOf_eq_one]
    simp only [← Units.val_pow_eq_pow_val, hu_pow, Units.val_one]
  · have hdu : u ^ d = 1 := Units.val_injective (by simpa only [Units.val_pow_eq_pow_val])
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hdu

end PrimitiveRootHelpers

/-! ### 2. First-order decomposition rows and Table 1 check -/

section Table1

/-- Suitability condition for a first-order decomposition $(q, m, r_1, r_2)$:
$1 < q$, $0 < m$, $1 < r_1$, $1 < r_2$, $q^m - 1 = r_1 r_2$, and $\gcd(r_1, r_2) = 1$. -/
def IsSuitableFirstOrderDecomp (q m r₁ r₂ : ℕ) : Prop :=
  1 < q ∧ 0 < m ∧ 1 < r₁ ∧ 1 < r₂ ∧ q ^ m - 1 = r₁ * r₂ ∧ Nat.Coprime r₁ r₂

@[simp, grind =]
theorem isSuitableFirstOrderDecomp_iff {q m r₁ r₂ : ℕ} :
    IsSuitableFirstOrderDecomp q m r₁ r₂ ↔
      1 < q ∧ 0 < m ∧ 1 < r₁ ∧ 1 < r₂ ∧ q ^ m - 1 = r₁ * r₂ ∧ Nat.Coprime r₁ r₂ :=
  Iff.rfl

/-- The 15 valid first-order decomposition entries $(q, m, r_1, r_2)$ for $q \in \{3, 5\}$ and
$3 \le m \le 10$, excluding $(5, 8, 313, 1284)$. -/
def table1ValidRows : List (ℕ × ℕ × ℕ × ℕ) :=
  [(3, 3, 13, 2), (3, 4, 5, 16), (3, 5, 121, 2), (3, 6, 7, 104), (3, 7, 1093, 2),
   (3, 8, 41, 160), (3, 9, 757, 26), (3, 10, 61, 968),
   (5, 3, 31, 4), (5, 4, 13, 48), (5, 5, 11, 284), (5, 6, 7, 2232), (5, 7, 19531, 4),
   (5, 9, 19, 102796), (5, 10, 33, 295928)]

/-- All 15 entries in `table1ValidRows` satisfy `IsSuitableFirstOrderDecomp`. -/
theorem table1_valid_rows_suitable :
    ∀ t ∈ table1ValidRows, IsSuitableFirstOrderDecomp t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  have h : table1ValidRows.all (fun t ↦
      decide (1 < t.1 ∧ 0 < t.2.1 ∧ 1 < t.2.2.1 ∧ 1 < t.2.2.2 ∧
        t.1 ^ t.2.1 - 1 = t.2.2.1 * t.2.2.2 ∧ Nat.Coprime t.2.2.1 t.2.2.2)) = true := by
    decide
  intro t ht
  exact isSuitableFirstOrderDecomp_iff.mpr (of_decide_eq_true (List.all_eq_true.mp h t ht))

/-- Disproof of $(q, m, r_1, r_2) = (5, 8, 313, 1284)$: $313 \cdot 1284 \neq 5^8 - 1$. -/
theorem table1_five_eight_printed_false : 313 * 1284 ≠ 5 ^ 8 - 1 := by
  decide

/-- Sharp repair for $(q, m, r_1) = (5, 8, 313)$: $r_2 = 1248$ satisfies
`IsSuitableFirstOrderDecomp 5 8 313 1248` (with $313 \cdot 1248 = 5^8 - 1$). -/
theorem table1_five_eight_repaired : IsSuitableFirstOrderDecomp 5 8 313 1248 := by
  simp only [isSuitableFirstOrderDecomp_iff]
  decide

end Table1

/-! ### 3. Section VI.A: Example 26 ($q = 3, m = 3, r_1 = 13, r_2 = 2$) -/

section Example26

local instance instFactPrimeThree_examples : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instNeZero26_examples : NeZero (3 ^ 3 - 1) := ⟨by decide⟩

/-- The Chinese-remainder additive isomorphism
$T : \mathbb{Z}_{26} \simeq_+ \mathbb{Z}_{13} \times \mathbb{Z}_2$ sending $1 \mapsto (1, 1)$ for
$q = 3, m = 3, n = 3^3 - 1 = 26, r_1 = 13, r_2 = 2$. -/
def example26Equiv : ZMod 26 ≃+ ZMod 13 × ZMod 2 :=
  (ZMod.chineseRemainder (by decide : Nat.Coprime 13 2)).toAddEquiv

theorem example26Equiv_def :
    example26Equiv = (ZMod.chineseRemainder (by decide : Nat.Coprime 13 2)).toAddEquiv := by
  rw [example26Equiv]

/-- `example26Equiv` sends $1 \in \mathbb{Z}_{26}$ to $(1, 1) \in \mathbb{Z}_{13} \times
\mathbb{Z}_2$. -/
@[simp]
theorem example26Equiv_one : example26Equiv 1 = (1, 1) := by
  decide

/-- For $q = 3$ and $r_1 = 13$, the multiplicative order $a = \mathrm{Ord}_{13}(3)$ is $3$. -/
theorem orderOf_three_zmod_13 : orderOf ((3 : ℕ) : ZMod 13) = 3 := by
  have hdvd : orderOf ((3 : ℕ) : ZMod 13) ∣ 3 := orderOf_dvd_of_pow_eq_one (by decide)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
  · exfalso
    have hpow := pow_orderOf_eq_one ((3 : ℕ) : ZMod 13)
    rw [h1, pow_one] at hpow
    revert hpow
    decide
  · exact h3

/-- For $r_1 = 13, r_2 = 2, a = 3, m = 3$, the first-order check diagram in
$\mathbb{Z}_{13} \times \mathbb{Z}_2$ is $\Gamma = \{(0, 0), (1, 0), (2, 0)\}$. -/
theorem firstOrderCheckDiagram_example26 :
    firstOrderCheckDiagram 13 2 3 3 =
      ({(0, 0), (1, 0), (2, 0)} : Finset (ZMod 13 × ZMod 2)) := by
  rw [firstOrderCheckDiagram_def]
  decide

/-- The inverse image $T^{-1}(\Gamma)$ in $\mathbb{Z}_{26}$ as a `Finset` is $\{0, 2, 14\}$. -/
theorem preimage_firstOrderCheckDiagram_example26 :
    Finset.univ.filter (fun x : ZMod 26 ↦
      example26Equiv x ∈ firstOrderCheckDiagram 13 2 3 3) =
      ({0, 2, 14} : Finset (ZMod 26)) := by
  rw [firstOrderCheckDiagram_example26]
  decide

/-- Set-level equality $T^{-1}(\Gamma) = \{0, 2, 14\} \subseteq \mathbb{Z}_{26}$. -/
theorem setPreimage_firstOrderCheckDiagram_example26 :
    example26Equiv ⁻¹' (firstOrderCheckDiagram 13 2 3 3 : Set (ZMod 13 × ZMod 2)) =
      ({0, 2, 14} : Set (ZMod 26)) := by
  have h := congrArg (fun s : Finset (ZMod 26) ↦ (s : Set (ZMod 26)))
    preimage_firstOrderCheckDiagram_example26
  simpa [Set.ext_iff] using h

/-- Check positions for $R_3^*(4, 3)$: for any extension field $E$ of $\mathbb{F}_3$ (`ZMod 3`)
and primitive $26$-th root of unity $\alpha \in E$, $\{0, 2, 14\} \subseteq \mathbb{Z}_{26}$ is a
set of check positions for
$R_3^*(4, 3) = \mathrm{puncturedGRMCode}\ (\mathrm{ZMod}\ 3)\ 3\ 3\ 4\ \alpha$. -/
theorem isCheckPositions_puncturedGRMCode_example26 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {α : E} (hα : IsPrimitiveRoot α 26) :
    IsCheckPositions (puncturedGRMCode (ZMod 3) 3 3 4 α) ({0, 2, 14} : Set (ZMod 26)) := by
  have h := isCheckPositions_puncturedGRMCode_dual_firstOrder (F := ZMod 3) (q := 3) (m := 3)
    (r₁ := 13) (r₂ := 2) (by decide : Fintype.card (ZMod 3) = 3) (by decide : 0 < 3)
    (by decide : 1 < 3 * (3 - 1)) example26Equiv hα
  rw [orderOf_three_zmod_13, setPreimage_firstOrderCheckDiagram_example26] at h
  exact h

/-- Information set for $R_3(1, 3)$: for any extension field $E$ of $\mathbb{F}_3$ (`ZMod 3`) and
primitive $26$-th root of unity $\alpha \in E$, $\{0, 1, \alpha^2, \alpha^{14}\}$ (represented on
`Option (ZMod 26)` by `{none, some 0, some 2, some 14}`) is an information set for
$R_3(1, 3) = \mathrm{grmCode}\ (\mathrm{ZMod}\ 3)\ 3\ 3\ 1\ \alpha$. -/
theorem isInformationSet_grmCode_example26 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {α : E} (hα : IsPrimitiveRoot α 26) :
    TauCeti.IsInformationSet (grmCode (ZMod 3) 3 3 1 α)
      ({none, some 0, some 2, some 14} : Set (Option (ZMod 26))) := by
  have h := isInformationSet_grmCode_firstOrder (F := ZMod 3) (q := 3) (m := 3)
    (r₁ := 13) (r₂ := 2) (by decide : Fintype.card (ZMod 3) = 3) (by decide : 0 < 3)
    (by decide : 1 < 3 * (3 - 1)) example26Equiv hα
  rw [orderOf_three_zmod_13, setPreimage_firstOrderCheckDiagram_example26] at h
  have hset :
      insert (none : Option (ZMod 26)) (some '' ({0, 2, 14} : Set (ZMod 26))) =
        ({none, some 0, some 2, some 14} : Set (Option (ZMod 26))) := by
    ext x; simp
  rwa [hset] at h

/-- The complement `some '' {0, 2, 14}ᶜ` is an information set for
$R_3(4, 3) = \mathrm{grmCode}\ (\mathrm{ZMod}\ 3)\ 3\ 3\ 4\ \alpha$. -/
theorem isInformationSet_grmCode_dual_example26 {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {α : E} (hα : IsPrimitiveRoot α 26) :
    TauCeti.IsInformationSet (grmCode (ZMod 3) 3 3 4 α)
      (some '' ({0, 2, 14} : Set (ZMod 26))ᶜ) := by
  have h := isInformationSet_grmCode_dual_firstOrder (F := ZMod 3) (q := 3) (m := 3)
    (r₁ := 13) (r₂ := 2) (by decide : Fintype.card (ZMod 3) = 3) (by decide : 0 < 3)
    (by decide : 1 < 3 * (3 - 1)) example26Equiv hα
  rw [orderOf_three_zmod_13, setPreimage_firstOrderCheckDiagram_example26] at h
  exact h

/-- Existence of a primitive $26$-th root of unity in `GaloisField 3 3`. -/
theorem exists_isPrimitiveRoot_galoisField_three_three :
    ∃ α : GaloisField 3 3, IsPrimitiveRoot α 26 :=
  exists_isPrimitiveRoot_galoisField 3 3 (by decide)

/-- Non-vacuity witness for $R_3(1, 3)$ over $\mathbb{F}_3$ and `GaloisField 3 3`. -/
theorem exists_example26_grmCode_witness :
    ∃ α : GaloisField 3 3,
      IsPrimitiveRoot α 26 ∧
      IsCheckPositions (puncturedGRMCode (ZMod 3) 3 3 4 α) ({0, 2, 14} : Set (ZMod 26)) ∧
      TauCeti.IsInformationSet (grmCode (ZMod 3) 3 3 1 α)
        ({none, some 0, some 2, some 14} : Set (Option (ZMod 26))) := by
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_galoisField_three_three
  exact ⟨α, hα, isCheckPositions_puncturedGRMCode_example26 hα,
    isInformationSet_grmCode_example26 hα⟩

/-- Literal field-element information set: for any field $E$ of cardinality $27 = 26 + 1$ extending
$\mathbb{F}_3$ and primitive $26$-th root of unity $\alpha \in E$, the subset
$\{0, 1, \alpha^2, \alpha^{14}\} \subseteq E$ is an information set for $R_3(1, 3)$ transferred
to `E`. -/
theorem isInformationSet_grmCode_example26_field {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 3) E] {α : E} (hα : IsPrimitiveRoot α 26)
    (hcard : Fintype.card E = 26 + 1) :
    TauCeti.IsInformationSet
      (TauCeti.reindex (grmCode (ZMod 3) 3 3 1 α) (fieldExpEnum 26 hα hcard).symm)
      ({0, 1, α ^ 2, α ^ 14} : Set E) := by
  have hset :
      insert (0 : E) ((fun i : ZMod 26 ↦ α ^ i.val) '' ({0, 2, 14} : Set (ZMod 26))) =
        ({0, 1, α ^ 2, α ^ 14} : Set E) := by
    have h0 : (0 : ZMod 26).val = 0 := rfl
    have h2 : (2 : ZMod 26).val = 2 := by decide
    have h14 : (14 : ZMod 26).val = 14 := by decide
    ext x
    simp [h0, h2, h14]
  have hset' :
      insert (none : Option (ZMod 26)) (some '' ({0, 2, 14} : Set (ZMod 26))) =
        ({none, some 0, some 2, some 14} : Set (Option (ZMod 26))) := by
    ext x; simp
  rw [← hset, ← fieldExpEnum_image_insert_none hα hcard ({0, 2, 14} : Set (ZMod 26)),
    Equiv.image_eq_preimage_symm (fieldExpEnum 26 hα hcard),
    TauCeti.isInformationSet_reindex_iff, hset']
  exact isInformationSet_grmCode_example26 hα

/-- Non-vacuity witness for the literal field-element information set of $R_3(1, 3)$ over
$\mathbb{F}_3$ and `GaloisField 3 3`. -/
theorem exists_example26_grmCode_field_witness :
    ∃ (inst : Fintype (GaloisField 3 3)) (α : GaloisField 3 3) (hα : IsPrimitiveRoot α 26)
      (hcard : @Fintype.card (GaloisField 3 3) inst = 26 + 1),
      TauCeti.IsInformationSet
        (TauCeti.reindex (grmCode (ZMod 3) 3 3 1 α)
          (@fieldExpEnum (GaloisField 3 3) 26 _ _ inst α hα hcard).symm)
        ({0, 1, α ^ 2, α ^ 14} : Set (GaloisField 3 3)) := by
  let inst : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  let _ : Fintype (GaloisField 3 3) := inst
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_galoisField_three_three
  have hcard : @Fintype.card (GaloisField 3 3) inst = 26 + 1 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 3 (by decide)]
    norm_num
  exact ⟨inst, α, hα, hcard, isInformationSet_grmCode_example26_field hα hcard⟩

end Example26

/-! ### 4. Remark 27 (`\label{obs1order}`): Dependence on $\alpha$ and $T$ -/

section Remark27

local instance instFactPrimeThree_rem27 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instNeZero26_rem27 : NeZero (3 ^ 3 - 1) := ⟨by decide⟩

/-- Multiplication by a unit $u \in (\mathbb{Z}_n)^\times$ as an additive automorphism
$\mathbb{Z}_n \simeq_+ \mathbb{Z}_n$. -/
def mulUnitAddEquiv {n : ℕ} (u : (ZMod n)ˣ) : ZMod n ≃+ ZMod n where
  toFun x := (u : ZMod n) * x
  invFun y := (u⁻¹ : (ZMod n)ˣ) * y
  left_inv x := by
    dsimp only; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv y := by
    dsimp only; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  map_add' x y := mul_add _ x y

@[simp, grind =]
theorem mulUnitAddEquiv_apply {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    mulUnitAddEquiv u x = (u : ZMod n) * x := by
  rw [mulUnitAddEquiv]; rfl

@[simp, grind =]
theorem mulUnitAddEquiv_symm {n : ℕ} (u : (ZMod n)ˣ) :
    (mulUnitAddEquiv u).symm = mulUnitAddEquiv u⁻¹ := by
  ext x; rfl

private lemma pow_val_mul_unit_eq {E : Type*} [CommMonoid E] {n : ℕ} {α : E}
    (hα : α ^ n = 1) (u : (ZMod n)ˣ) (a i : ZMod n) :
    ((α ^ ((u : ZMod n).val)) ^ a.val) ^ i.val = (α ^ a.val) ^ ((u : ZMod n) * i).val := by
  calc ((α ^ (u : ZMod n).val) ^ a.val) ^ i.val
      = α ^ (a.val * ((u : ZMod n).val * i.val)) := by
          rw [← pow_mul, ← pow_mul, mul_left_comm]
    _ = (α ^ a.val) ^ (n * ((u : ZMod n).val * i.val / n) + (u : ZMod n).val * i.val % n) := by
          rw [pow_mul, Nat.div_add_mod]
    _ = ((α ^ n) ^ a.val) ^ ((u : ZMod n).val * i.val / n) *
          (α ^ a.val) ^ ((u : ZMod n).val * i.val % n) := by
          rw [pow_add, pow_mul, pow_right_comm α a.val n]
    _ = (α ^ a.val) ^ ((u : ZMod n) * i).val := by
          rw [hα, one_pow, one_pow, one_mul, ← ZMod.val_mul]

/-- Replacing the primitive $n$-th root $\alpha$ by $\alpha^u$ ($u \in (\mathbb{Z}_n)^\times$)
reindexes `cyclicCodeOfDefiningSet F α Dstar` by multiplication by $u$. -/
theorem cyclicCodeOfDefiningSet_pow_unit {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (u : (ZMod n)ˣ)
    (Dstar : Finset (ZMod n)) :
    cyclicCodeOfDefiningSet F (α ^ (u : ZMod n).val) Dstar =
      TauCeti.reindex (cyclicCodeOfDefiningSet F α Dstar) (mulUnitAddEquiv u).toEquiv := by
  ext c
  rw [mem_cyclicCodeOfDefiningSet_iff, TauCeti.mem_reindex]
  constructor
  · intro hc
    refine ⟨fun j ↦ c ((u⁻¹ : (ZMod n)ˣ) * j),
      mem_cyclicCodeOfDefiningSet_iff.mpr fun a ha ↦ ?_,
      fun i ↦ by simp [← mul_assoc, ← Units.val_mul]⟩
    rw [evalCyclicWord_def]
    have hsum :
        (∑ j : ZMod n, algebraMap F E (c ((u⁻¹ : (ZMod n)ˣ) * j)) * (α ^ a.val) ^ j.val) =
          ∑ i : ZMod n, algebraMap F E (c i) * ((α ^ (u : ZMod n).val) ^ a.val) ^ i.val := by
      refine Fintype.sum_equiv (mulUnitAddEquiv u⁻¹).toEquiv _ _ fun j ↦ ?_
      change algebraMap F E (c ((u⁻¹ : (ZMod n)ˣ) * j)) * (α ^ a.val) ^ j.val =
        algebraMap F E (c ((u⁻¹ : (ZMod n)ˣ) * j)) *
          ((α ^ (u : ZMod n).val) ^ a.val) ^ ((u⁻¹ : (ZMod n)ˣ) * j).val
      rw [pow_val_mul_unit_eq hα.pow_eq_one u a ((u⁻¹ : (ZMod n)ˣ) * j)]
      simp [← mul_assoc, ← Units.val_mul]
    rw [hsum, ← evalCyclicWord_def]
    exact hc a ha
  · rintro ⟨f, hf, hfc⟩ a ha
    rw [evalCyclicWord_def]
    have hsum :
        (∑ i : ZMod n, algebraMap F E (c i) * ((α ^ (u : ZMod n).val) ^ a.val) ^ i.val) =
          ∑ j : ZMod n, algebraMap F E (f j) * (α ^ a.val) ^ j.val := by
      refine Fintype.sum_equiv (mulUnitAddEquiv u).toEquiv _ _ fun i ↦ ?_
      change algebraMap F E (c i) * ((α ^ (u : ZMod n).val) ^ a.val) ^ i.val =
        algebraMap F E (f ((u : ZMod n) * i)) * (α ^ a.val) ^ ((u : ZMod n) * i).val
      rw [pow_val_mul_unit_eq hα.pow_eq_one u a i, ← hfc i]
      rfl
    rw [hsum, ← evalCyclicWord_def]
    exact mem_cyclicCodeOfDefiningSet_iff.mp hf a ha

/-- Replacing the primitive $(q^m - 1)$-th root $\alpha$ by $\alpha^u$ reindexes
`puncturedGRMCode F q m ρ α` by `mulUnitAddEquiv u`. -/
theorem puncturedGRMCode_pow_unit {F E : Type*} [Field F] [Field E] [Algebra F E]
    (q m ρ : ℕ) [NeZero (q ^ m - 1)] {α : E} (hα : IsPrimitiveRoot α (q ^ m - 1))
    (u : (ZMod (q ^ m - 1))ˣ) :
    puncturedGRMCode F q m ρ (α ^ (u : ZMod (q ^ m - 1)).val) =
      TauCeti.reindex (puncturedGRMCode F q m ρ α) (mulUnitAddEquiv u).toEquiv := by
  rw [puncturedGRMCode_def, puncturedGRMCode_def, cyclicCodeOfDefiningSet_pow_unit hα u]

/-- Replacing the primitive $(q^m - 1)$-th root $\alpha$ by $\alpha^u$ reindexes
`grmCode F q m ρ α` by `(mulUnitAddEquiv u).toEquiv.optionCongr`. -/
theorem grmCode_pow_unit {F E : Type*} [Field F] [Field E] [Algebra F E]
    (q m ρ : ℕ) [NeZero (q ^ m - 1)] {α : E} (hα : IsPrimitiveRoot α (q ^ m - 1))
    (u : (ZMod (q ^ m - 1))ˣ) :
    grmCode F q m ρ (α ^ (u : ZMod (q ^ m - 1)).val) =
      TauCeti.reindex (grmCode F q m ρ α) (mulUnitAddEquiv u).toEquiv.optionCongr := by
  by_cases hρ : ρ < m * (q - 1)
  · rw [grmCode_eq_parityExtension_puncturedGRMCode hρ,
      grmCode_eq_parityExtension_puncturedGRMCode hρ,
      puncturedGRMCode_pow_unit q m ρ hα u, TauCeti.parityExtension_reindex]
  · have hle : m * (q - 1) ≤ ρ := Nat.le_of_not_lt hρ
    rw [grmCode_eq_top_of_le hle, grmCode_eq_top_of_le hle, TauCeti.reindex_top]

/-- Selecting a different primitive root $\alpha^u$ ($u \in (\mathbb{Z}_n)^\times$) with additive
isomorphism $T$ yields the same check-position property as keeping $\alpha$ and replacing $T$ by
`(mulUnitAddEquiv u⁻¹).trans T`. -/
theorem isCheckPositions_pow_unit_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n r₁ r₂ : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (u : (ZMod n)ˣ)
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (Dstar : Finset (ZMod n)) (Γ : Set (ZMod r₁ × ZMod r₂)) :
    IsCheckPositions (cyclicCodeOfDefiningSet F (α ^ (u : ZMod n).val) Dstar) (T ⁻¹' Γ) ↔
      IsCheckPositions (cyclicCodeOfDefiningSet F α Dstar)
        (((mulUnitAddEquiv u⁻¹).trans T) ⁻¹' Γ) := by
  rw [cyclicCodeOfDefiningSet_pow_unit hα u Dstar]
  have hpre :
      (T ⁻¹' Γ) = (mulUnitAddEquiv u).toEquiv ⁻¹' (((mulUnitAddEquiv u⁻¹).trans T) ⁻¹' Γ) := by
    ext x; simp [← mul_assoc, ← Units.val_mul]
  rw [hpre, isCheckPositions_reindex_iff]

/-- Punctured GRM specialization of `isCheckPositions_pow_unit_iff`: using $\alpha^u$ with $T$
is equivalent to using $\alpha$ with `(mulUnitAddEquiv u⁻¹).trans T`. -/
theorem isCheckPositions_puncturedGRMCode_pow_unit_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] {q m ρ r₁ r₂ : ℕ} [NeZero (q ^ m - 1)] {α : E}
    (hα : IsPrimitiveRoot α (q ^ m - 1)) (u : (ZMod (q ^ m - 1))ˣ)
    (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂) (Γ : Set (ZMod r₁ × ZMod r₂)) :
    IsCheckPositions (puncturedGRMCode F q m ρ (α ^ (u : ZMod (q ^ m - 1)).val)) (T ⁻¹' Γ) ↔
      IsCheckPositions (puncturedGRMCode F q m ρ α)
        (((mulUnitAddEquiv u⁻¹).trans T) ⁻¹' Γ) := by
  rw [puncturedGRMCode_def, puncturedGRMCode_def]
  exact isCheckPositions_pow_unit_iff hα u T (puncturedGRMDefiningSet q m ρ) Γ

private lemma preimage_optionCongr_insert_none_image_some {n r₁ r₂ : ℕ} (u : (ZMod n)ˣ)
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (Γ : Set (ZMod r₁ × ZMod r₂)) :
    (mulUnitAddEquiv u).toEquiv.optionCongr ⁻¹'
        insert none (some '' (((mulUnitAddEquiv u⁻¹).trans T) ⁻¹' Γ)) =
      insert none (some '' (T ⁻¹' Γ)) := by
  ext x
  cases x with
  | none => simp
  | some i => simp [← mul_assoc, ← Units.val_mul]

private lemma preimage_optionCongr_image_some_compl {n r₁ r₂ : ℕ} (u : (ZMod n)ˣ)
    (T : ZMod n ≃+ ZMod r₁ × ZMod r₂) (Γ : Set (ZMod r₁ × ZMod r₂)) :
    (mulUnitAddEquiv u).toEquiv.optionCongr ⁻¹'
        (some '' (((mulUnitAddEquiv u⁻¹).trans T) ⁻¹' Γ)ᶜ) =
      some '' (T ⁻¹' Γ)ᶜ := by
  ext x
  cases x with
  | none => simp
  | some i => simp [← mul_assoc, ← Units.val_mul]

/-- Changing $\alpha$ to $\alpha^u$ on `grmCode F q m ρ α` with `insert none (some '' (T ⁻¹' Γ))`
is equivalent to keeping $\alpha$ and replacing $T$ by `(mulUnitAddEquiv u⁻¹).trans T`. -/
theorem isInformationSet_grmCode_pow_unit_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {q m ρ r₁ r₂ : ℕ} [NeZero (q ^ m - 1)] {α : E} (hα : IsPrimitiveRoot α (q ^ m - 1))
    (u : (ZMod (q ^ m - 1))ˣ) (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂)
    (Γ : Set (ZMod r₁ × ZMod r₂)) :
    TauCeti.IsInformationSet (grmCode F q m ρ (α ^ (u : ZMod (q ^ m - 1)).val))
        (insert none (some '' (T ⁻¹' Γ))) ↔
      TauCeti.IsInformationSet (grmCode F q m ρ α)
        (insert none (some '' (((mulUnitAddEquiv u⁻¹).trans T) ⁻¹' Γ))) := by
  rw [grmCode_pow_unit q m ρ hα u, ← preimage_optionCongr_insert_none_image_some u T Γ,
    TauCeti.isInformationSet_reindex_iff]

/-- Changing $\alpha$ to $\alpha^u$ on `grmCode F q m ρ α` with `some '' (T ⁻¹' Γ)ᶜ` is
equivalent to keeping $\alpha$ and replacing $T$ by `(mulUnitAddEquiv u⁻¹).trans T`. -/
theorem isInformationSet_grmCode_dual_pow_unit_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] {q m ρ r₁ r₂ : ℕ} [NeZero (q ^ m - 1)] {α : E}
    (hα : IsPrimitiveRoot α (q ^ m - 1)) (u : (ZMod (q ^ m - 1))ˣ)
    (T : ZMod (q ^ m - 1) ≃+ ZMod r₁ × ZMod r₂) (Γ : Set (ZMod r₁ × ZMod r₂)) :
    TauCeti.IsInformationSet (grmCode F q m ρ (α ^ (u : ZMod (q ^ m - 1)).val))
        (some '' (T ⁻¹' Γ)ᶜ) ↔
      TauCeti.IsInformationSet (grmCode F q m ρ α)
        (some '' (((mulUnitAddEquiv u⁻¹).trans T) ⁻¹' Γ)ᶜ) := by
  rw [grmCode_pow_unit q m ρ hα u, ← preimage_optionCongr_image_some_compl u T Γ,
    TauCeti.isInformationSet_reindex_iff]

/-- Under `fieldExpEnum`, the subset of $E$ produced by $(\alpha^u, T)$ equals the subset
produced by $(\alpha, (x \mapsto u^{-1} x) \circ T^{-1})$. -/
theorem fieldExpEnum_pow_unit_image_preimage {E : Type*} [Field E] [Fintype E] {n r₁ r₂ : ℕ}
    [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (u : (ZMod n)ˣ)
    (hcard : Fintype.card E = n + 1) (T : ZMod n ≃+ ZMod r₁ × ZMod r₂)
    (Γ : Set (ZMod r₁ × ZMod r₂)) :
    have hαu : IsPrimitiveRoot (α ^ (u : ZMod n).val) n :=
      hα.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
    fieldExpEnum n hαu hcard '' insert none (some '' (T ⁻¹' Γ)) =
      fieldExpEnum n hα hcard '' insert none (some '' (((mulUnitAddEquiv u⁻¹).trans T) ⁻¹' Γ)) := by
  intro hαu
  ext y
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_preimage]
  constructor
  · rintro ⟨j, rfl | ⟨i, hi, rfl⟩, rfl⟩
    · exact ⟨none, Or.inl rfl, by simp⟩
    · refine ⟨some ((u : ZMod n) * i), Or.inr ⟨(u : ZMod n) * i, ?_, rfl⟩, ?_⟩
      · simpa [← mul_assoc, ← Units.val_mul] using hi
      · rw [fieldExpEnum_some, fieldExpEnum_some, ← pow_mul,
          ← Nat.div_add_mod ((u : ZMod n).val * i.val) n, pow_add, pow_mul, hα.pow_eq_one,
          one_pow, one_mul, ← ZMod.val_mul]
  · rintro ⟨j, rfl | ⟨i, hi, rfl⟩, rfl⟩
    · exact ⟨none, Or.inl rfl, by simp⟩
    · refine ⟨some ((u⁻¹ : (ZMod n)ˣ) * i), Or.inr ⟨(u⁻¹ : (ZMod n)ˣ) * i, hi, rfl⟩, ?_⟩
      rw [fieldExpEnum_some, fieldExpEnum_some, ← pow_mul,
        ← Nat.div_add_mod ((u : ZMod n).val * ((u⁻¹ : (ZMod n)ˣ) * i).val) n,
        pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul, ← ZMod.val_mul]
      simp [← mul_assoc, ← Units.val_mul]

/-- Any construction assigning a subset of coordinates to each additive isomorphism
$T : \mathbb{Z}_n \simeq_+ \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ produces at most
$|\mathrm{Aut}(\mathbb{Z}_n \to \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2})|$ distinct outputs. -/
theorem ncard_range_le_card_addEquiv {n r₁ r₂ : ℕ} [NeZero n] [NeZero r₁] [NeZero r₂]
    {α : Type*} (f : (ZMod n ≃+ ZMod r₁ × ZMod r₂) → α) :
    (Set.range f).ncard ≤ Nat.card (ZMod n ≃+ ZMod r₁ × ZMod r₂) := by
  have : Finite (ZMod n ≃+ ZMod r₁ × ZMod r₂) :=
    Finite.of_injective
      (fun T : ZMod n ≃+ ZMod r₁ × ZMod r₂ ↦ (T : ZMod n → ZMod r₁ × ZMod r₂))
      DFunLike.coe_injective
  rw [← Set.image_univ, ← Set.ncard_univ (ZMod n ≃+ ZMod r₁ × ZMod r₂)]
  exact Set.ncard_image_le Set.finite_univ

/-- Alternative additive isomorphism $\mathbb{Z}_{26} \simeq_+ \mathbb{Z}_{13} \times \mathbb{Z}_2$
sending $1 \mapsto (2, 1)$ for $R_3(1, 3)$. -/
def example26EquivAlt : ZMod 26 ≃+ ZMod 13 × ZMod 2 :=
  (mulUnitAddEquiv ⟨15, 7, by decide, by decide⟩).trans example26Equiv

theorem preimage_firstOrderCheckDiagram_example26Alt :
    Finset.univ.filter (fun x : ZMod 26 ↦
      example26EquivAlt x ∈ firstOrderCheckDiagram 13 2 3 3) =
      ({0, 14, 20} : Finset (ZMod 26)) := by
  rw [firstOrderCheckDiagram_example26]
  decide

/-- Different isomorphisms `example26Equiv` and `example26EquivAlt` produce two genuine, distinct
information sets for $R_3(1, 3)$. -/
theorem example26_distinct_informationSets {E : Type*} [Field E] [Algebra (ZMod 3) E]
    {α : E} (hα : IsPrimitiveRoot α 26) :
    let I₁ : Set (Option (ZMod 26)) :=
      insert none (some '' (example26Equiv ⁻¹'
        (firstOrderCheckDiagram 13 2 3 3 : Set (ZMod 13 × ZMod 2))))
    let I₂ : Set (Option (ZMod 26)) :=
      insert none (some '' (example26EquivAlt ⁻¹'
        (firstOrderCheckDiagram 13 2 3 3 : Set (ZMod 13 × ZMod 2))))
    TauCeti.IsInformationSet (grmCode (ZMod 3) 3 3 1 α) I₁ ∧
      TauCeti.IsInformationSet (grmCode (ZMod 3) 3 3 1 α) I₂ ∧
      I₁ ≠ I₂ := by
  have h1 := isInformationSet_grmCode_firstOrder (F := ZMod 3) (q := 3) (m := 3)
    (r₁ := 13) (r₂ := 2) (by decide : Fintype.card (ZMod 3) = 3) (by decide : 0 < 3)
    (by decide : 1 < 3 * (3 - 1)) example26Equiv hα
  have h2 := isInformationSet_grmCode_firstOrder (F := ZMod 3) (q := 3) (m := 3)
    (r₁ := 13) (r₂ := 2) (by decide : Fintype.card (ZMod 3) = 3) (by decide : 0 < 3)
    (by decide : 1 < 3 * (3 - 1)) example26EquivAlt hα
  rw [orderOf_three_zmod_13] at h1 h2
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  have hmem : (some (2 : ZMod 26)) ∈
      insert (none : Option (ZMod 26)) (some '' (example26Equiv ⁻¹'
        (firstOrderCheckDiagram 13 2 3 3 : Set (ZMod 13 × ZMod 2)))) := by
    rw [setPreimage_firstOrderCheckDiagram_example26]; simp
  rw [heq] at hmem
  have hmem2 : (2 : ZMod 26) ∈ Finset.univ.filter (fun x : ZMod 26 ↦
      example26EquivAlt x ∈ firstOrderCheckDiagram 13 2 3 3) := by
    rcases hmem with h | ⟨x, hx, hxq⟩
    · cases h
    · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by cases hxq; exact hx⟩
  rw [preimage_firstOrderCheckDiagram_example26Alt] at hmem2
  revert hmem2; decide

end Remark27

end Papers.arxiv_2401_16911
