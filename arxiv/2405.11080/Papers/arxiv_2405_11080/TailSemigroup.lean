module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram Bogart, Seyed Amin Seyed Fakhari,
   "Unboundedness of irreducible decompositions of numerical semigroups", arXiv:2405.11080,
   https://arxiv.org/abs/2405.11080, DOI: https://doi.org/10.1080/00927872.2024.2409325.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.IrreducibleDecomp

/-!
# Unbounded Irreducible Decompositions of Tail Numerical Semigroups

Formalization of the second construction (tail numerical semigroups
`S_n = {0} ∪ {n + 1, n + 2, ...}`) and the negative answer to the question of Delgado,
García-Sánchez, and Rosales from Tristram Bogart and Seyed Amin Seyed Fakhari, *Unboundedness of
irreducible decompositions of numerical semigroups* (`arXiv:2405.11080v1`), under standard Lean
axioms.

For every `n ≥ 1`, the tail numerical semigroup `tailNumericalSemigroup n` (written shorthand in
the paper as `{n + 1, n + 2, ...}` with `0` implicit) has Frobenius number `n`, maximal possible
multiplicity `n + 1`, pseudo-Frobenius set `{1, ..., n}`, and big pseudo-Frobenius set
`{⌊n / 2⌋ + 1, ..., n}`. Using the shifted factorial sequence `a_0 = 1`, `a_{i + 1} = a_i! + a_i`
(`factorialShiftSeq`), choosing `n` with `⌊n / 2⌋ + 1 ≤ n - a_{k - 1}` and
`a_{k - 1}! ∣ n - a_{k - 1}` forces each candidate Frobenius set `ξ(n - a_i)` (`i < k`) to be the
singleton `{n - a_i}`. By the Rosales–Branco lower bound, every irreducible decomposition of
`tailNumericalSemigroup n` then requires at least `k` irreducible components.

## Main declarations

- `Papers.«arxiv-2405.11080».tailNumericalSemigroup`,
  `Papers.«arxiv-2405.11080».tailNumericalSemigroup_def`,
  `Papers.«arxiv-2405.11080».mem_tailNumericalSemigroup_iff`,
  `Papers.«arxiv-2405.11080».tailNumericalSemigroup_zero`
- `Papers.«arxiv-2405.11080».isNumericalSemigroup_tailNumericalSemigroup`,
  `Papers.«arxiv-2405.11080».numericalGaps_tailNumericalSemigroup`,
  `Papers.«arxiv-2405.11080».numericalGenus_tailNumericalSemigroup`,
  `Papers.«arxiv-2405.11080».numericalConductor_tailNumericalSemigroup`,
  `Papers.«arxiv-2405.11080».numericalFrobenius_tailNumericalSemigroup`,
  `Papers.«arxiv-2405.11080».numericalMultiplicity_tailNumericalSemigroup`,
  `Papers.«arxiv-2405.11080».pseudoFrobenius_tailNumericalSemigroup`,
  `Papers.«arxiv-2405.11080».bigPseudoFrobenius_tailNumericalSemigroup`,
  `Papers.«arxiv-2405.11080».isIrreducibleNumerical_tailNumericalSemigroup_iff`
- `Papers.«arxiv-2405.11080».factorialShiftSeq`,
  `Papers.«arxiv-2405.11080».factorialShiftSeq_def`,
  `Papers.«arxiv-2405.11080».factorialShiftSeq_zero`,
  `Papers.«arxiv-2405.11080».factorialShiftSeq_succ`,
  `Papers.«arxiv-2405.11080».factorialShiftSeq_pos`,
  `Papers.«arxiv-2405.11080».strictMono_factorialShiftSeq`
- `Papers.«arxiv-2405.11080».mem_closure_insert_tailNumericalSemigroup_iff`,
  `Papers.«arxiv-2405.11080».notMem_closure_insert_tailNumericalSemigroup_iff`,
  `Papers.«arxiv-2405.11080».irredFrobeniusCandidates_tailNumericalSemigroup_factorialShiftSeq`,
  `Papers.«arxiv-2405.11080».le_rosalesBrancoLowerBound_tailNumericalSemigroup`
- `Papers.«arxiv-2405.11080».exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge`,
  `Papers.«arxiv-2405.11080».exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge_int`,
  `Papers.«arxiv-2405.11080».exists_tailNumericalSemigroup_irredDecompNumber_ge`,
  `Papers.«arxiv-2405.11080».not_exists_bound_isIrreducibleDecomp_card`,
  `Papers.«arxiv-2405.11080».not_exists_int_bound_isIrreducibleDecomp_card`
- `Papers.«arxiv-2405.11080».irredDecompNumber_tailNumericalSemigroup_three`,
  `Papers.«arxiv-2405.11080».irredDecompNumber_tailNumericalSemigroup_five`

## Source correspondence

Source: `main.tex` (`arXiv:2405.11080v1`):
- `\label{sec:intro}` (lines 242, 254–256): maximal-multiplicity tail family
  `numericalMultiplicity_tailNumericalSemigroup` and negative answer to Delgado, García-Sánchez,
  and Rosales (`not_exists_bound_isIrreducibleDecomp_card`,
  `not_exists_int_bound_isIrreducibleDecomp_card`).
- `\label{sec:constructions}` (lines 315–329, Second Construction):
  - `tailNumericalSemigroup`, `numericalFrobenius_tailNumericalSemigroup`,
    `pseudoFrobenius_tailNumericalSemigroup` (line 322), and
    `bigPseudoFrobenius_tailNumericalSemigroup` (line 324).
  - `factorialShiftSeq`, `mem_closure_insert_tailNumericalSemigroup_iff`,
    `notMem_closure_insert_tailNumericalSemigroup_iff`,
    `irredFrobeniusCandidates_tailNumericalSemigroup_factorialShiftSeq`, and
    `le_rosalesBrancoLowerBound_tailNumericalSemigroup` (line 327).
  - Unbounded irreducible component count for tail semigroups (lines 317–319):
    `exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge`,
    `exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge_int`, and
    `exists_tailNumericalSemigroup_irredDecompNumber_ge`.
-/

public section

namespace Papers.arxiv_2405_11080

open AddSubmonoid

/-! ### Tail numerical semigroup `S_n = {0} ∪ {n + 1, n + 2, ...}` and its invariants -/

section TailSemigroup

/-- The tail numerical semigroup `{0} ∪ {n + 1, n + 2, ...}` consisting of `0` together with all
natural numbers strictly greater than `n`. -/
def tailNumericalSemigroup (n : ℕ) : AddSubmonoid ℕ where
  carrier := {m : ℕ | m = 0 ∨ n < m}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | ha) (rfl | hb)
    · exact Or.inl rfl
    all_goals exact Or.inr (by omega)

/-- Exact defining formula for `tailNumericalSemigroup`. -/
theorem tailNumericalSemigroup_def (n : ℕ) :
    tailNumericalSemigroup n =
      { carrier := {m : ℕ | m = 0 ∨ n < m}
        zero_mem' := Or.inl rfl
        add_mem' := by
          rintro a b (rfl | ha) (rfl | hb)
          · exact Or.inl rfl
          all_goals exact Or.inr (by omega) } := by rfl

/-- An integer `m : ℕ` belongs to `tailNumericalSemigroup n` iff `m = 0` or `n < m`. -/
@[simp, grind =]
theorem mem_tailNumericalSemigroup_iff {n m : ℕ} :
    m ∈ tailNumericalSemigroup n ↔ m = 0 ∨ n < m := Iff.rfl

/-- At `n = 0`, `tailNumericalSemigroup 0` is the full submonoid `⊤`. -/
@[simp]
theorem tailNumericalSemigroup_zero : tailNumericalSemigroup 0 = ⊤ := by
  ext m
  simp only [mem_tailNumericalSemigroup_iff, mem_top, iff_true]
  omega

/-- For every `n : ℕ`, `tailNumericalSemigroup n` is a numerical semigroup. -/
theorem isNumericalSemigroup_tailNumericalSemigroup (n : ℕ) :
    (tailNumericalSemigroup n).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨n + 1, fun _ hm ↦ mem_tailNumericalSemigroup_iff.mpr (Or.inr (by omega))⟩

/-- The gap set of `tailNumericalSemigroup n` is the integer interval `Set.Icc 1 n`. -/
theorem numericalGaps_tailNumericalSemigroup (n : ℕ) :
    (tailNumericalSemigroup n).numericalGaps = Set.Icc 1 n := by
  ext m
  rw [mem_numericalGaps, mem_tailNumericalSemigroup_iff, Set.mem_Icc]
  omega

/-- The genus (number of gaps) of `tailNumericalSemigroup n` equals `n`. -/
theorem numericalGenus_tailNumericalSemigroup (n : ℕ) :
    (tailNumericalSemigroup n).numericalGenus = n := by
  rw [numericalGenus_def, numericalGaps_tailNumericalSemigroup, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- For `1 ≤ n`, the Frobenius number of `tailNumericalSemigroup n` equals `n`. -/
theorem numericalFrobenius_tailNumericalSemigroup {n : ℕ} (hn : 1 ≤ n) :
    (tailNumericalSemigroup n).numericalFrobenius = n :=
  (numericalFrobenius_eq_natCast_iff (tailNumericalSemigroup n) n).mpr
    ⟨by rw [mem_tailNumericalSemigroup_iff]; omega,
      fun _ hk ↦ mem_tailNumericalSemigroup_iff.mpr (Or.inr hk)⟩

/-- For `1 ≤ n`, the conductor of `tailNumericalSemigroup n` equals `n + 1`. -/
theorem numericalConductor_tailNumericalSemigroup {n : ℕ} (hn : 1 ≤ n) :
    (tailNumericalSemigroup n).numericalConductor = n + 1 := by
  have h1 := numericalFrobenius_add_one (tailNumericalSemigroup n)
  have hF := numericalFrobenius_tailNumericalSemigroup hn
  omega

/-- The multiplicity of `tailNumericalSemigroup n` is `n + 1`, the largest possible multiplicity
for a numerical semigroup of Frobenius number `n`. -/
theorem numericalMultiplicity_tailNumericalSemigroup (n : ℕ) :
    (tailNumericalSemigroup n).numericalMultiplicity = n + 1 := by
  have hS := isNumericalSemigroup_tailNumericalSemigroup n
  apply le_antisymm
  · exact numericalMultiplicity_le (mem_tailNumericalSemigroup_iff.mpr (Or.inr (by omega)))
      (by omega)
  · have hmem := numericalMultiplicity_mem hS
    have hpos := numericalMultiplicity_pos hS
    rw [mem_tailNumericalSemigroup_iff] at hmem
    omega

/-- For `1 ≤ n`, the set of pseudo-Frobenius numbers of `tailNumericalSemigroup n` is `{1, ..., n}`
cast to `ℤ`. -/
theorem pseudoFrobenius_tailNumericalSemigroup {n : ℕ} (hn : 1 ≤ n) :
    (tailNumericalSemigroup n).pseudoFrobenius = ((↑) : ℕ → ℤ) '' Set.Icc 1 n := by
  have hS := isNumericalSemigroup_tailNumericalSemigroup n
  have hne : tailNumericalSemigroup n ≠ ⊤ := fun htop ↦ by
    have h1 : 1 ∈ tailNumericalSemigroup n := htop ▸ trivial
    rw [mem_tailNumericalSemigroup_iff] at h1
    omega
  ext x
  constructor
  · intro hx
    have hpos := pos_of_mem_pseudoFrobenius hS hne hx
    have hx_eq : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hpos.le
    have hnot : x.toNat ∉ tailNumericalSemigroup n :=
      (mem_pseudoFrobenius_natCast_iff.mp (hx_eq.symm ▸ hx)).1
    rw [mem_tailNumericalSemigroup_iff] at hnot
    exact ⟨x.toNat, Set.mem_Icc.mpr ⟨by omega, by omega⟩, hx_eq⟩
  · rintro ⟨m, hm, rfl⟩
    rw [Set.mem_Icc] at hm
    rw [mem_pseudoFrobenius_natCast_iff, mem_tailNumericalSemigroup_iff]
    refine ⟨by omega, fun s hs hs0 ↦ ?_⟩
    rw [mem_tailNumericalSemigroup_iff] at hs ⊢
    omega

/-- For `1 ≤ n`, the set of big pseudo-Frobenius numbers of `tailNumericalSemigroup n` is
`Set.Icc (n / 2 + 1) n`. -/
theorem bigPseudoFrobenius_tailNumericalSemigroup {n : ℕ} (hn : 1 ≤ n) :
    (tailNumericalSemigroup n).bigPseudoFrobenius = Set.Icc (n / 2 + 1) n := by
  ext a
  rw [mem_bigPseudoFrobenius_iff, pseudoFrobenius_tailNumericalSemigroup hn,
    numericalFrobenius_tailNumericalSemigroup hn, Nat.cast_injective.mem_set_image, Set.mem_Icc,
    Set.mem_Icc]
  omega

/-- The tail semigroup `tailNumericalSemigroup n` is irreducible if and only if `n ≤ 2`. -/
theorem isIrreducibleNumerical_tailNumericalSemigroup_iff {n : ℕ} :
    (tailNumericalSemigroup n).IsIrreducibleNumerical ↔ n ≤ 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [isIrreducibleNumerical_top]
  · rw [isIrreducibleNumerical_iff_conductor_genus,
      numericalConductor_tailNumericalSemigroup (by omega),
      numericalGenus_tailNumericalSemigroup]
    refine ⟨fun h ↦ by omega, fun hle ↦ ⟨isNumericalSemigroup_tailNumericalSemigroup n, by omega⟩⟩

end TailSemigroup

/-! ### Shifted factorial sequence and singleton candidate Frobenius sets -/

section FactorialShift

/-- The shifted factorial sequence `a_0 = 1`, `a_{i + 1} = a_i! + a_i` used to separate candidate
Frobenius sets of `tailNumericalSemigroup n`. -/
def factorialShiftSeq : ℕ → ℕ
  | 0 => 1
  | i + 1 => (factorialShiftSeq i).factorial + factorialShiftSeq i

/-- Recursive defining equation for `factorialShiftSeq`. -/
theorem factorialShiftSeq_def (i : ℕ) :
    factorialShiftSeq i =
      match i with
      | 0 => 1
      | j + 1 => (factorialShiftSeq j).factorial + factorialShiftSeq j := by
  cases i <;> rfl

/-- Base value `factorialShiftSeq 0 = 1`. -/
@[simp, grind =]
theorem factorialShiftSeq_zero : factorialShiftSeq 0 = 1 := by rfl

/-- Step recurrence `factorialShiftSeq (i + 1) = (factorialShiftSeq i)! + factorialShiftSeq i`. -/
@[simp, grind =]
theorem factorialShiftSeq_succ (i : ℕ) :
    factorialShiftSeq (i + 1) = (factorialShiftSeq i).factorial + factorialShiftSeq i := by rfl

/-- Every term of `factorialShiftSeq` is at least `1`. -/
theorem factorialShiftSeq_pos (i : ℕ) : 1 ≤ factorialShiftSeq i := by
  induction i with
  | zero => simp
  | succ i _ =>
    rw [factorialShiftSeq_succ]
    have hfac := Nat.factorial_pos (factorialShiftSeq i)
    omega

/-- The sequence `factorialShiftSeq` is strictly increasing. -/
theorem strictMono_factorialShiftSeq : StrictMono factorialShiftSeq :=
  strictMono_nat_of_lt_succ fun i ↦ by
    rw [factorialShiftSeq_succ]
    have hfac := Nat.factorial_pos (factorialShiftSeq i)
    omega

/-- For `m ≤ n`, an integer `m` lies in the submonoid generated by `tailNumericalSemigroup n` and
`t` if and only if `t` divides `m`. -/
theorem mem_closure_insert_tailNumericalSemigroup_iff {n t m : ℕ} (hm : m ≤ n) :
    m ∈ closure (insert t (tailNumericalSemigroup n : Set ℕ)) ↔ t ∣ m := by
  constructor
  · intro hmem
    revert hm
    refine closure_induction (motive := fun x _ ↦ x ≤ n → t ∣ x) ?_ (fun _ ↦ dvd_zero t) ?_ hmem
    · rintro x (rfl | hx) hxle
      · exact dvd_rfl
      · rw [SetLike.mem_coe, mem_tailNumericalSemigroup_iff] at hx
        rcases hx with rfl | hgt
        · exact dvd_zero t
        · omega
    · intro x y _ _ ihx ihy hxyle
      exact dvd_add (ihx (by omega)) (ihy (by omega))
  · rintro ⟨c, rfl⟩
    have ht_mem : t ∈ closure (insert t (tailNumericalSemigroup n : Set ℕ)) :=
      subset_closure (Set.mem_insert t _)
    simpa [mul_comm, smul_eq_mul] using nsmul_mem ht_mem c

/-- For `a ≤ n`, `n - a + t` is excluded from the submonoid generated by `tailNumericalSemigroup n`
and `t` if and only if `t ≤ a` and `t` does not divide `n - a`. -/
theorem notMem_closure_insert_tailNumericalSemigroup_iff {n a t : ℕ} (ha : a ≤ n) :
    n - a + t ∉ closure (insert t (tailNumericalSemigroup n : Set ℕ)) ↔
      t ≤ a ∧ ¬ t ∣ n - a := by
  by_cases hta : t ≤ a
  · rw [mem_closure_insert_tailNumericalSemigroup_iff (by omega), Nat.dvd_add_self_right]
    exact ⟨fun hndvd ↦ ⟨hta, hndvd⟩, fun ⟨_, hndvd⟩ ↦ hndvd⟩
  · refine ⟨fun hnot ↦ False.elim (hnot ?_), fun ⟨hle, _⟩ ↦ absurd hle hta⟩
    exact subset_closure (Set.mem_insert_of_mem t
      (mem_tailNumericalSemigroup_iff.mpr (Or.inr (by omega))))

/-- If `n / 2 + 1 ≤ n - factorialShiftSeq (k - 1)` and `(factorialShiftSeq (k - 1))! ∣
n - factorialShiftSeq (k - 1)`, then for every `i < k`, the candidate Frobenius set of
`tailNumericalSemigroup n` at `n - factorialShiftSeq i` is the singleton
`{n - factorialShiftSeq i}`. -/
theorem irredFrobeniusCandidates_tailNumericalSemigroup_factorialShiftSeq {k n : ℕ}
    (hbig : n / 2 + 1 ≤ n - factorialShiftSeq (k - 1))
    (hdvd : (factorialShiftSeq (k - 1)).factorial ∣ n - factorialShiftSeq (k - 1))
    {i : ℕ} (hi : i < k) :
    (tailNumericalSemigroup n).irredFrobeniusCandidates (n - factorialShiftSeq i) =
      {n - factorialShiftSeq i} := by
  have ha_lt_n : ∀ j ≤ k - 1, factorialShiftSeq j < n := fun j hj ↦ by
    have hmono := strictMono_factorialShiftSeq.monotone hj
    omega
  have hback : ∀ d ≤ k - 1, ∀ t : ℕ,
      n - factorialShiftSeq (k - 1 - d) + t ∉
        closure (insert t (tailNumericalSemigroup n : Set ℕ)) → t = 0 := by
    intro d
    induction d with
    | zero =>
      intro hd t hnot
      by_contra ht0
      have ha_le : factorialShiftSeq (k - 1 - 0) ≤ n := (ha_lt_n (k - 1 - 0) (by omega)).le
      obtain ⟨ht_le, hndvd⟩ :=
        (notMem_closure_insert_tailNumericalSemigroup_iff ha_le).mp hnot
      simp only [Nat.sub_zero] at ht_le hndvd
      exact hndvd (dvd_trans (Nat.dvd_factorial (Nat.pos_of_ne_zero ht0) ht_le) hdvd)
    | succ d ih =>
      intro hd1 t hnot
      by_contra ht0
      set j := k - 1 - (d + 1)
      have hj_succ : j + 1 = k - 1 - d := by omega
      have hj_le : factorialShiftSeq j ≤ n := (ha_lt_n j (by omega)).le
      have hj1_le : factorialShiftSeq (j + 1) ≤ n := (ha_lt_n (j + 1) (by omega)).le
      obtain ⟨ht_le, hndvd⟩ := (notMem_closure_insert_tailNumericalSemigroup_iff hj_le).mp hnot
      have ht_fac : t ∣ (factorialShiftSeq j).factorial :=
        Nat.dvd_factorial (Nat.pos_of_ne_zero ht0) ht_le
      have hsub_eq :
          (n - factorialShiftSeq (j + 1)) + (factorialShiftSeq j).factorial =
            n - factorialShiftSeq j := by
        rw [factorialShiftSeq_succ] at hj1_le ⊢
        omega
      have hndvd_next : ¬ t ∣ n - factorialShiftSeq (j + 1) := fun hdvd_next ↦
        hndvd (hsub_eq ▸ dvd_add hdvd_next ht_fac)
      have ht_le_next : t ≤ factorialShiftSeq (j + 1) :=
        ht_le.trans (strictMono_factorialShiftSeq.monotone (by omega))
      have hnot_next :
          n - factorialShiftSeq (j + 1) + t ∉
            closure (insert t (tailNumericalSemigroup n : Set ℕ)) :=
        (notMem_closure_insert_tailNumericalSemigroup_iff hj1_le).mpr ⟨ht_le_next, hndvd_next⟩
      rw [hj_succ] at hnot_next
      exact ht0 (ih (by omega) t hnot_next)
  apply Set.Subset.antisymm
  · intro b hb
    obtain ⟨t, rfl, hnot⟩ := mem_irredFrobeniusCandidates_iff.mp hb
    have hd : k - 1 - i ≤ k - 1 := Nat.sub_le _ _
    have hki : k - 1 - (k - 1 - i) = i := by omega
    have ht0 : t = 0 := hback (k - 1 - i) hd t (hki.symm ▸ hnot)
    simp [ht0]
  · rw [Set.singleton_subset_iff]
    refine self_mem_irredFrobeniusCandidates ?_
    rw [mem_tailNumericalSemigroup_iff]
    have hi_lt := ha_lt_n i (by omega)
    have hi_pos := factorialShiftSeq_pos i
    omega

/-- Under the divisibility and big-pseudo-Frobenius conditions on `n` for `1 ≤ k`, the
Rosales–Branco lower bound of `tailNumericalSemigroup n` is at least `k`. -/
theorem le_rosalesBrancoLowerBound_tailNumericalSemigroup {k n : ℕ} (hk : 1 ≤ k)
    (hbig : n / 2 + 1 ≤ n - factorialShiftSeq (k - 1))
    (hdvd : (factorialShiftSeq (k - 1)).factorial ∣ n - factorialShiftSeq (k - 1)) :
    k ≤ (tailNumericalSemigroup n).rosalesBrancoLowerBound := by
  have hn1 : 1 ≤ n := by omega
  let A : Finset ℕ := (Finset.range k).image (fun i ↦ n - factorialShiftSeq i)
  have hA_sub : (A : Set ℕ) ⊆ (tailNumericalSemigroup n).bigPseudoFrobenius := by
    rw [bigPseudoFrobenius_tailNumericalSemigroup hn1]
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    rw [Finset.mem_range] at hi
    have hmono : factorialShiftSeq i ≤ factorialShiftSeq (k - 1) :=
      strictMono_factorialShiftSeq.monotone (by omega)
    rw [Set.mem_Icc]
    omega
  have hA_single :
      ∀ a ∈ A, (tailNumericalSemigroup n).irredFrobeniusCandidates a = {a} := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact irredFrobeniusCandidates_tailNumericalSemigroup_factorialShiftSeq hbig hdvd
      (Finset.mem_range.mp hi)
  have hA_card : A.card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    have hi_le : factorialShiftSeq i ≤ n := by
      have hmono := strictMono_factorialShiftSeq.monotone (by omega : i ≤ k - 1)
      omega
    have hj_le : factorialShiftSeq j ≤ n := by
      have hmono := strictMono_factorialShiftSeq.monotone (by omega : j ≤ k - 1)
      omega
    dsimp only at hij
    exact strictMono_factorialShiftSeq.injective (by omega)
  rw [← hA_card]
  exact card_le_rosalesBrancoLowerBound_of_singleton_candidates
    (isNumericalSemigroup_tailNumericalSemigroup n) hA_sub hA_single

end FactorialShift

/-! ### Unboundedness of irreducible decompositions and concrete benchmarks -/

section UnboundedDecompositions

/-- For every natural number `k`, there exists `n ≥ 1` such that every finite irreducible
decomposition of `tailNumericalSemigroup n` has at least `k` irreducible components. -/
theorem exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ ℱ : Finset (AddSubmonoid ℕ),
      (tailNumericalSemigroup n).IsIrreducibleDecomp ℱ → k ≤ ℱ.card := by
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨1, le_rfl, fun _ _ ↦ Nat.zero_le _⟩
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set M := factorialShiftSeq (k - 1)
    set n := 3 * M.factorial + M
    have hM_pos : 1 ≤ M := factorialShiftSeq_pos (k - 1)
    have hM_fac : M ≤ M.factorial := Nat.self_le_factorial M
    have hbig : n / 2 + 1 ≤ n - M := by omega
    have hdvd : M.factorial ∣ n - M := ⟨3, by omega⟩
    refine ⟨n, by omega, fun ℱ hℱ ↦ ?_⟩
    exact (le_rosalesBrancoLowerBound_tailNumericalSemigroup hk hbig hdvd).trans
      (rosalesBrancoLowerBound_le_card_of_isIrreducibleDecomp
        (isNumericalSemigroup_tailNumericalSemigroup n) hℱ)

/-- Integer-quantified form of `exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge`: for
every integer `k : ℤ`, there exists `n ≥ 1` such that every finite irreducible decomposition of
`tailNumericalSemigroup n` has at least `k` irreducible components. -/
theorem exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge_int (k : ℤ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ ℱ : Finset (AddSubmonoid ℕ),
      (tailNumericalSemigroup n).IsIrreducibleDecomp ℱ → k ≤ (ℱ.card : ℤ) := by
  obtain ⟨n, hn, hcard⟩ := exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge k.toNat
  refine ⟨n, hn, fun ℱ hℱ ↦ ?_⟩
  have hle := hcard ℱ hℱ
  omega

/-- For every natural number `k`, there exists `n ≥ 1` whose tail numerical semigroup has minimum
irreducible decomposition number at least `k`. -/
theorem exists_tailNumericalSemigroup_irredDecompNumber_ge (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ k ≤ (tailNumericalSemigroup n).irredDecompNumber := by
  obtain ⟨n, hn, hcard⟩ := exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge k
  exact ⟨n, hn,
    (le_irredDecompNumber_iff (isNumericalSemigroup_tailNumericalSemigroup n)).mpr hcard⟩

/-- Negative answer to the question of Delgado, García-Sánchez, and Rosales: there is no natural
number `N` such that every numerical semigroup admits an irreducible decomposition with at most `N`
components. -/
theorem not_exists_bound_isIrreducibleDecomp_card :
    ¬ ∃ N : ℕ, ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
      ∃ ℱ : Finset (AddSubmonoid ℕ), S.IsIrreducibleDecomp ℱ ∧ ℱ.card ≤ N := by
  rintro ⟨N, hN⟩
  obtain ⟨n, -, hk⟩ := exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge (N + 1)
  obtain ⟨ℱ, hℱ, hle⟩ :=
    hN (tailNumericalSemigroup n) (isNumericalSemigroup_tailNumericalSemigroup n)
  have hge := hk ℱ hℱ
  omega

/-- Integer-bound form of `not_exists_bound_isIrreducibleDecomp_card`: there is no integer `N : ℤ`
bounding the minimum number of irreducible components across all numerical semigroups. -/
theorem not_exists_int_bound_isIrreducibleDecomp_card :
    ¬ ∃ N : ℤ, ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
      ∃ ℱ : Finset (AddSubmonoid ℕ), S.IsIrreducibleDecomp ℱ ∧ (ℱ.card : ℤ) ≤ N := by
  rintro ⟨N, hN⟩
  obtain ⟨n, -, hk⟩ := exists_tailNumericalSemigroup_card_isIrreducibleDecomp_ge_int (N + 1)
  obtain ⟨ℱ, hℱ, hle⟩ :=
    hN (tailNumericalSemigroup n) (isNumericalSemigroup_tailNumericalSemigroup n)
  have hge := hk ℱ hℱ
  omega

private lemma two_le_irredDecompNumber_tailNumericalSemigroup {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ (tailNumericalSemigroup n).irredDecompNumber := by
  have hS := isNumericalSemigroup_tailNumericalSemigroup n
  have hne : tailNumericalSemigroup n ≠ ⊤ := fun htop ↦ by
    have h1 : 1 ∈ tailNumericalSemigroup n := htop ▸ trivial
    rw [mem_tailNumericalSemigroup_iff] at h1
    omega
  have hnot_irr : ¬ (tailNumericalSemigroup n).IsIrreducibleNumerical := by
    rw [isIrreducibleNumerical_tailNumericalSemigroup_iff]
    omega
  rw [le_irredDecompNumber_iff hS]
  intro ℱ hℱ
  have hpos : 1 ≤ ℱ.card := (hℱ.nonempty_of_ne_top hne).card_pos
  by_contra hlt
  obtain ⟨I, rfl⟩ := Finset.card_eq_one.mp (by omega : ℱ.card = 1)
  have hI_eq : I = tailNumericalSemigroup n := by simpa using hℱ.inf_eq
  exact hnot_irr (hI_eq ▸ hℱ.isIrreducibleNumerical (Finset.mem_singleton_self I))

/-- Concrete benchmark: `tailNumericalSemigroup 3 = {0, 4, 5, 6, ...}` is reducible and has minimum
irreducible decomposition number `2`. -/
theorem irredDecompNumber_tailNumericalSemigroup_three :
    (tailNumericalSemigroup 3).irredDecompNumber = 2 := by
  apply le_antisymm
  · refine (irredDecompNumber_le_bigPseudoFrobenius
      (isNumericalSemigroup_tailNumericalSemigroup 3)).trans ?_
    rw [bigPseudoFrobenius_tailNumericalSemigroup (by decide), ← Finset.coe_Icc,
      Set.ncard_coe_finset, Nat.card_Icc]
  · exact two_le_irredDecompNumber_tailNumericalSemigroup (by decide)

/-- Concrete benchmark: `tailNumericalSemigroup 5 = {0, 6, 7, 8, ...}` has `3` big pseudo-Frobenius
numbers (`{3, 4, 5}`) while its minimum irreducible decomposition number is `2` (attained by
intersecting `{0, 2, 4} ∪ {6, 7, ...}` and `{0, 3} ∪ {5, 6, ...}`), showing that
`|BPF(S_n)|` can strictly exceed `irredDecompNumber`. -/
theorem irredDecompNumber_tailNumericalSemigroup_five :
    (tailNumericalSemigroup 5).irredDecompNumber = 2 ∧
      (tailNumericalSemigroup 5).bigPseudoFrobenius.ncard = 3 := by
  classical
  refine ⟨le_antisymm ?_ (two_le_irredDecompNumber_tailNumericalSemigroup (by decide)), ?_⟩
  · let I₁ : AddSubmonoid ℕ :=
      { carrier := {m : ℕ | m = 0 ∨ m = 2 ∨ m = 4 ∨ 5 < m}
        zero_mem' := Or.inl rfl
        add_mem' := by
          intro a b ha hb
          change a = 0 ∨ a = 2 ∨ a = 4 ∨ 5 < a at ha
          change b = 0 ∨ b = 2 ∨ b = 4 ∨ 5 < b at hb
          change a + b = 0 ∨ a + b = 2 ∨ a + b = 4 ∨ 5 < a + b
          omega }
    let I₂ : AddSubmonoid ℕ :=
      { carrier := {m : ℕ | m = 0 ∨ m = 3 ∨ 4 < m}
        zero_mem' := Or.inl rfl
        add_mem' := by
          intro a b ha hb
          change a = 0 ∨ a = 3 ∨ 4 < a at ha
          change b = 0 ∨ b = 3 ∨ 4 < b at hb
          change a + b = 0 ∨ a + b = 3 ∨ 4 < a + b
          omega }
    have hI₁_S : I₁.IsNumericalSemigroup :=
      (isNumericalSemigroup_iff_exists_bound _).mpr
        ⟨6, fun _ hm ↦ Or.inr (Or.inr (Or.inr (by omega)))⟩
    have hI₁_F : I₁.numericalFrobenius = (5 : ℕ) :=
      (numericalFrobenius_eq_natCast_iff I₁ 5).mpr
        ⟨fun h ↦ by change 5 = 0 ∨ 5 = 2 ∨ 5 = 4 ∨ 5 < 5 at h; omega,
          fun _ hk ↦ Or.inr (Or.inr (Or.inr hk))⟩
    have hI₁_c := numericalFrobenius_add_one I₁
    have hI₁_gaps : I₁.numericalGaps = ({1, 3, 5} : Set ℕ) := by
      ext m
      rw [mem_numericalGaps]
      change ¬ (m = 0 ∨ m = 2 ∨ m = 4 ∨ 5 < m) ↔ m ∈ ({1, 3, 5} : Set ℕ)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    have hI₁_g : I₁.numericalGenus = 3 := by
      rw [numericalGenus_def, hI₁_gaps]
      simp
    have hI₁_irr : I₁.IsIrreducibleNumerical :=
      isIrreducibleNumerical_iff_conductor_genus.mpr ⟨hI₁_S, Or.inl (by omega)⟩
    have hI₂_S : I₂.IsNumericalSemigroup :=
      (isNumericalSemigroup_iff_exists_bound _).mpr ⟨5, fun _ hm ↦ Or.inr (Or.inr (by omega))⟩
    have hI₂_F : I₂.numericalFrobenius = (4 : ℕ) :=
      (numericalFrobenius_eq_natCast_iff I₂ 4).mpr
        ⟨fun h ↦ by change 4 = 0 ∨ 4 = 3 ∨ 4 < 4 at h; omega,
          fun _ hk ↦ Or.inr (Or.inr hk)⟩
    have hI₂_c := numericalFrobenius_add_one I₂
    have hI₂_gaps : I₂.numericalGaps = ({1, 2, 4} : Set ℕ) := by
      ext m
      rw [mem_numericalGaps]
      change ¬ (m = 0 ∨ m = 3 ∨ 4 < m) ↔ m ∈ ({1, 2, 4} : Set ℕ)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    have hI₂_g : I₂.numericalGenus = 3 := by
      rw [numericalGenus_def, hI₂_gaps]
      simp
    have hI₂_irr : I₂.IsIrreducibleNumerical :=
      isIrreducibleNumerical_iff_conductor_genus.mpr ⟨hI₂_S, Or.inr (by omega)⟩
    have hdecomp : (tailNumericalSemigroup 5).IsIrreducibleDecomp {I₁, I₂} := by
      rw [isIrreducibleDecomp_iff]
      refine ⟨?_, ?_⟩
      · intro I hI
        rcases Finset.mem_insert.mp hI with rfl | hI₂
        · exact hI₁_irr
        · exact (Finset.mem_singleton.mp hI₂) ▸ hI₂_irr
      · rw [Finset.inf_insert, Finset.inf_singleton]
        ext m
        change (m ∈ I₁ ∧ m ∈ I₂) ↔ m ∈ tailNumericalSemigroup 5
        rw [mem_tailNumericalSemigroup_iff]
        change ((m = 0 ∨ m = 2 ∨ m = 4 ∨ 5 < m) ∧ (m = 0 ∨ m = 3 ∨ 4 < m)) ↔ m = 0 ∨ 5 < m
        omega
    exact (irredDecompNumber_le_card hdecomp).trans Finset.card_le_two
  · rw [bigPseudoFrobenius_tailNumericalSemigroup (by decide), ← Finset.coe_Icc,
      Set.ncard_coe_finset, Nat.card_Icc]

end UnboundedDecompositions

end Papers.arxiv_2405_11080
