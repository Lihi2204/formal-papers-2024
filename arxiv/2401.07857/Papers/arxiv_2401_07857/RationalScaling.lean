module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Borobia, Roberto Canogar, "A
   simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue
   Problem for integers", arXiv:2401.07857 (v1), https://arxiv.org/abs/2401.07857v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07857.PartitionedRules
import Mathlib.Data.Rat.Lemmas

/-!
# Rational Scaling, Denominator-LCM Clearing, and Homogeneous Descent

Formalization of Subsection 8.1 (, `main.tex`, lines 1718--1758)
of Borobia and Canogar (`arXiv:2401.07857v1`):
1. Dividing a $C_{\mathbb{Z},3}$-realizable integer multiset by a positive integer $q > 0$ yields a
   $C_{\mathbb{Q},3}$-realizable rational multiset (`IsCZ3Realizable.div_int_pos` and
   `isCS3Realizable_rat_div_of_isCZ3Realizable`), together with the non-degenerate $q = -1 < 0$
   counterexample $\Lambda = \{2, -1, -1\}$
   (`isCZ3Realizable_two_neg_one_neg_one`,
   `not_isCS3Realizable_div_neg_one_two_neg_one_neg_one`, and
   `exists_cz3_and_ne_zero_not_cs3_div`).
2. Shift-tracked $C_{S,3}$ derivations (`CS3DerivationWithShifts` and
   `isCS3Realizable_iff_exists_cs3DerivationWithShifts`), positive integer list least common
   multiples (`posIntListLcm`), rational denominator-and-shift LCM clearing to $C_{\mathbb{Z},3}$
   (`isCZ3Realizable_lcm_mul_of_cs3DerivationWithShifts`,
   `exists_isCZ3Realizable_lcm_mul_of_cs3DerivationWithShifts`, and
   `IsCS3Realizable.exists_pos_mul_isCZ3Realizable`), and six-rule rational clearing to
   $C_{\mathbb{Z},6}$ (`IsCS6Realizable.exists_pos_mul_isCZ6Realizable`).
3. Equivalence between positive-integer homogeneous descent for $C_{\mathbb{Z},3}$ and
   entry-denominator-LCM clearing over $\mathbb{Q}$ (`cz3_int_descent_iff_rat_lcm_conjecture` and
   `cz3_int_descent_iff_ratDen_lcm_conjecture`), together with the unconditional reverse
   implications (`isCS3Realizable_of_isCZ3Realizable_lcm_mul` and
   `isCS3Realizable_of_isCZ3Realizable_ratDen_lcm_mul`).

All results in this module hold under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_07857.IsCZ3Realizable.div_int_pos`,
  `Papers.arxiv_2401_07857.IsCZ6Realizable.div_int_pos`,
  `Papers.arxiv_2401_07857.isCS3Realizable_rat_div_of_isCZ3Realizable`
* `Papers.arxiv_2401_07857.isCZ3Realizable_two_neg_one_neg_one`,
  `Papers.arxiv_2401_07857.not_isCS3Realizable_div_neg_one_two_neg_one_neg_one`,
  `Papers.arxiv_2401_07857.exists_cz3_and_ne_zero_not_cs3_div`
* `Papers.arxiv_2401_07857.CS3DerivationWithShifts`,
  `Papers.arxiv_2401_07857.isCS3Realizable_iff_exists_cs3DerivationWithShifts`,
  `Papers.arxiv_2401_07857.posIntListLcm`,
  `Papers.arxiv_2401_07857.posIntListLcm_pos`,
  `Papers.arxiv_2401_07857.dvd_posIntListLcm`,
  `Papers.arxiv_2401_07857.isCZ3Realizable_lcm_mul_of_cs3DerivationWithShifts`,
  `Papers.arxiv_2401_07857.exists_isCZ3Realizable_lcm_mul_of_cs3DerivationWithShifts`,
  `Papers.arxiv_2401_07857.IsCS3Realizable.exists_pos_mul_isCZ3Realizable`,
  `Papers.arxiv_2401_07857.IsCS6Realizable.exists_pos_mul_isCZ6Realizable`
* `Papers.arxiv_2401_07857.isCS3Realizable_of_isCZ3Realizable_lcm_mul`,
  `Papers.arxiv_2401_07857.isCS3Realizable_of_isCZ3Realizable_ratDen_lcm_mul`,
  `Papers.arxiv_2401_07857.cz3_int_descent_iff_rat_lcm_conjecture`,
  `Papers.arxiv_2401_07857.cz3_int_descent_iff_ratDen_lcm_conjecture`,
  `Papers.arxiv_2401_07857.compensationIntegerDescentConjecture_iff_cz6_int_descent`

## Source correspondence

* Subsection 8.1 (, `main.tex:1718-1758`):
  - Lemma 29 (, `main.tex:1724-1729`):
    `IsCZ3Realizable.div_int_pos`, `isCS3Realizable_rat_div_of_isCZ3Realizable`, and negative-$q$
    counterexample `isCZ3Realizable_two_neg_one_neg_one`,
    `not_isCS3Realizable_div_neg_one_two_neg_one_neg_one`, `exists_cz3_and_ne_zero_not_cs3_div`.
  - Lemma 30 (, `main.tex:1731-1740`):
    `CS3DerivationWithShifts`, `isCS3Realizable_iff_exists_cs3DerivationWithShifts`,
    `posIntListLcm`, `isCZ3Realizable_lcm_mul_of_cs3DerivationWithShifts`,
    `exists_isCZ3Realizable_lcm_mul_of_cs3DerivationWithShifts`,
    `IsCS3Realizable.exists_pos_mul_isCZ3Realizable`,
    `IsCS6Realizable.exists_pos_mul_isCZ6Realizable`.
  - Conjecture 31 & descent reduction (, `main.tex:1748-1755`):
    `isCS3Realizable_of_isCZ3Realizable_lcm_mul`,
    `isCS3Realizable_of_isCZ3Realizable_ratDen_lcm_mul`,
    `cz3_int_descent_iff_rat_lcm_conjecture`,
    `cz3_int_descent_iff_ratDen_lcm_conjecture`.

## Formalization Notes

* In Lemma 29 (, `main.tex:1724-1726` of `arXiv:2401.07857v1`),
  the statement quantifies over "any integer $q$" and the proof (`main.tex:1728-1729`) scales all
  shift parameters in rules (ii) and (iii) by $1/q$. Beyond the tacit nonzero denominator
  condition $q \neq 0$, positivity of the scaled shift parameters ($1/q > 0$) and preservation of
  ordered Perron dominance require $q > 0$. For $q = -1 \neq 0$ and $\Lambda = \{2, -1, -1\}$,
  $\Lambda$ is $C_{\mathbb{Z},3}$-realizable (`isCZ3Realizable_two_neg_one_neg_one`), whereas
  dividing by $q = -1$ produces $\{-2, 1, 1\}$, which admits no ordered Perron root and is not
  $C_{\mathbb{Q},3}$-realizable (`not_isCS3Realizable_div_neg_one_two_neg_one_neg_one`). Lemma 29
  is formalized sharply under `0 < q` (`IsCZ3Realizable.div_int_pos` and
  `isCS3Realizable_rat_div_of_isCZ3Realizable`).
-/

public section

namespace Papers.arxiv_2401_07857

open Matrix

private lemma strictMono_intCast_rat : StrictMono (Int.castRingHom ℚ) :=
  fun _ _ h ↦ by simpa using (Int.cast_lt (R := ℚ)).mpr h

/-! ### 1. Positive Integer Division from `C_{ℤ,3}` to `C_{ℚ,3}` and Negative-`q` Counterexample -/

/-- Dividing every entry of a `C_{ℤ,3}`-realizable integer multiset `Λ` by a positive integer
`q > 0` produces a `C_{ℚ,3}`-realizable rational multiset. -/
theorem IsCZ3Realizable.div_int_pos {Λ : Multiset ℤ} (hΛ : IsCZ3Realizable Λ)
    {q : ℤ} (hq : 0 < q) :
    IsCS3Realizable (Λ.map fun x : ℤ ↦ (x : ℚ) / (q : ℚ)) := by
  have hZ : IsCS3Realizable Λ := isCS3Realizable_int_iff_isCZ3Realizable.mpr hΛ
  have hQ : IsCS3Realizable (Λ.map (Int.castRingHom ℚ)) :=
    hZ.map_of_strictMono strictMono_intCast_rat
  have hq_inv : (0 : ℚ) < (q : ℚ)⁻¹ := inv_pos.mpr (Int.cast_pos.mpr hq)
  have hscaled := hQ.smul_pos hq_inv
  simpa [Multiset.map_map, Function.comp_def, div_eq_inv_mul] using hscaled

/-- Dividing every entry of a `C_{ℤ,6}`-realizable integer multiset `Λ` by a positive integer
`q > 0` produces a `C_{ℚ,6}`-realizable rational multiset. -/
theorem IsCZ6Realizable.div_int_pos {Λ : Multiset ℤ} (hΛ : IsCZ6Realizable Λ)
    {q : ℤ} (hq : 0 < q) :
    IsCS6Realizable (Λ.map fun x : ℤ ↦ (x : ℚ) / (q : ℚ)) := by
  have hZ : IsCS6Realizable Λ := isCS6Realizable_int_iff_isCZ6Realizable.mpr hΛ
  have hQ : IsCS6Realizable (Λ.map (Int.castRingHom ℚ)) :=
    hZ.map_of_strictMono strictMono_intCast_rat
  have hq_inv : (0 : ℚ) < (q : ℚ)⁻¹ := inv_pos.mpr (Int.cast_pos.mpr hq)
  have hscaled := hQ.smul_pos hq_inv
  simpa [Multiset.map_map, Function.comp_def, div_eq_inv_mul] using hscaled

/-- Tuple-indexed form of positive-integer rational division: if `{lam 0, ..., lam (n - 1)}` is
`C_{ℤ,3}`-realizable and `0 < q`, then `{lam 0 / q, ..., lam (n - 1) / q}` is
`C_{ℚ,3}`-realizable. -/
theorem isCS3Realizable_rat_div_of_isCZ3Realizable {n : ℕ} {lam : Fin n → ℤ}
    (hΛ : IsCZ3Realizable (List.ofFn lam : Multiset ℤ)) {q : ℤ} (hq : 0 < q) :
    IsCS3Realizable (List.ofFn (fun i ↦ (lam i : ℚ) / (q : ℚ)) : Multiset ℚ) := by
  have hdiv := hΛ.div_int_pos hq
  rw [Multiset.map_coe, List.map_ofFn] at hdiv
  exact hdiv

/-- The zero-trace three-element integer multiset `{2, -1, -1}` is `C_{ℤ,3}`-realizable. -/
theorem isCZ3Realizable_two_neg_one_neg_one : IsCZ3Realizable {2, -1, -1} := by
  have h00 : IsCZ3Realizable ((0 : ℤ) ::ₘ (0 : ℤ) ::ₘ 0) := by
    simpa using isCZ3Realizable_singleton_zero.add isCZ3Realizable_singleton_zero
  have hr00 : IsOrderedPerronRoot ((0 : ℤ) ::ₘ (0 : ℤ) ::ₘ 0) 0 := by
    rw [isOrderedPerronRoot_cons_self_iff]
    exact ⟨le_rfl, fun x hx ↦ by rw [Multiset.mem_singleton.mp hx, abs_zero]⟩
  have h1 := h00.rule_iii hr00 le_rfl
  have h10 : IsCZ3Realizable ((1 : ℤ) ::ₘ (0 : ℤ) ::ₘ {(-1 : ℤ)}) := by
    have hjoin := h1.add isCZ3Realizable_singleton_zero
    have heq : (((0 + 1 : ℤ) ::ₘ (0 - 1 : ℤ) ::ₘ 0) + {(0 : ℤ)}) =
        ((1 : ℤ) ::ₘ (0 : ℤ) ::ₘ {(-1 : ℤ)}) := by
      simp only [zero_add, zero_sub, Multiset.cons_add]
      exact congrArg ((1 : ℤ) ::ₘ ·) (Multiset.cons_swap (-1 : ℤ) 0 0)
    rwa [heq] at hjoin
  have hr10 : IsOrderedPerronRoot ((1 : ℤ) ::ₘ (0 : ℤ) ::ₘ {(-1 : ℤ)}) 1 := by
    rw [isOrderedPerronRoot_cons_self_iff]
    refine ⟨zero_le_one, fun x hx ↦ ?_⟩
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · simp
    · rw [Multiset.mem_singleton.mp hx']; decide
  have h2 := h10.rule_iii hr10 le_rfl
  simpa using h2

/-- Dividing the `C_{ℤ,3}`-realizable multiset `{2, -1, -1}` by `q = -1 ≠ 0` yields `{-2, 1, 1}`,
which has no ordered Perron root and is not `C_{ℚ,3}`-realizable. -/
theorem not_isCS3Realizable_div_neg_one_two_neg_one_neg_one :
    ¬ IsCS3Realizable (({2, -1, -1} : Multiset ℤ).map fun x : ℤ ↦ (x : ℚ) / ((-1 : ℤ) : ℚ)) := by
  intro h
  have hC : Matrix.IsCRealizable
      ((({2, -1, -1} : Multiset ℤ).map fun x : ℤ ↦ (x : ℚ) / ((-1 : ℤ) : ℚ))) :=
    isCRealizable_iff_isCS6Realizable.mpr h.isCS6Realizable
  obtain ⟨r, hr⟩ := hC.exists_isOrderedPerronRoot
  obtain ⟨hr_mem, hr_le⟩ := (isOrderedPerronRoot_def _ _).mp hr
  have hmem_neg_two :
      (-2 : ℚ) ∈ (({2, -1, -1} : Multiset ℤ).map fun x : ℤ ↦ (x : ℚ) / ((-1 : ℤ) : ℚ)) := by
    simp; norm_num
  have hge : (2 : ℚ) ≤ r := by
    have h1 := hr_le (-2 : ℚ) hmem_neg_two
    norm_num at h1
    exact h1
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.mem_cons, Multiset.mem_singleton] at hr_mem
  rcases hr_mem with rfl | rfl | rfl <;> norm_num at hge

/-- There exist a `C_{ℤ,3}`-realizable integer multiset `Λ` and a nonzero integer `q ≠ 0` such that
dividing `Λ` entrywise by `q` is not `C_{ℚ,3}`-realizable. -/
theorem exists_cz3_and_ne_zero_not_cs3_div :
    ∃ (Λ : Multiset ℤ) (q : ℤ),
      IsCZ3Realizable Λ ∧ q ≠ 0 ∧ ¬ IsCS3Realizable (Λ.map fun x : ℤ ↦ (x : ℚ) / (q : ℚ)) :=
  ⟨{2, -1, -1}, -1, isCZ3Realizable_two_neg_one_neg_one, by decide,
    not_isCS3Realizable_div_neg_one_two_neg_one_neg_one⟩

/-! ### 2. Shift-Tracked `C_{S,3}` Derivations, LCM Clearing, and Six-Rule Rational Clearing -/

/-- Inductive `C_{S,3}` derivation relation recording in chronological order the exact list `εs` of
positive shift parameters applied in `rule_ii` and `rule_iii` steps, while leaving `εs` unchanged
on `join` steps. -/
inductive CS3DerivationWithShifts {S : Type*} [Ring S] [LinearOrder S] :
    Multiset (Multiset S) → List S → Multiset (Multiset S) → Prop
  | refl (F : Multiset (Multiset S)) : CS3DerivationWithShifts F [] F
  | join (Γ₁ Γ₂ : Multiset S) (R F' : Multiset (Multiset S)) {εs : List S}
      (hrest : CS3DerivationWithShifts ((Γ₁ + Γ₂) ::ₘ R) εs F') :
      CS3DerivationWithShifts (Γ₁ ::ₘ Γ₂ ::ₘ R) εs F'
  | rule_ii {r ε : S} {Δ : Multiset S} (R F' : Multiset (Multiset S)) {εs : List S}
      (hr : IsOrderedPerronRoot (r ::ₘ Δ) r) (hε : 0 < ε)
      (hrest : CS3DerivationWithShifts (((r + ε) ::ₘ Δ) ::ₘ R) εs F') :
      CS3DerivationWithShifts ((r ::ₘ Δ) ::ₘ R) (ε :: εs) F'
  | rule_iii {r a ε : S} {Δ : Multiset S} (R F' : Multiset (Multiset S)) {εs : List S}
      (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (ha : a ≤ 0) (hε : 0 < ε)
      (hrest : CS3DerivationWithShifts (((r + ε) ::ₘ (a - ε) ::ₘ Δ) ::ₘ R) εs F') :
      CS3DerivationWithShifts ((r ::ₘ a ::ₘ Δ) ::ₘ R) (ε :: εs) F'

/-- Forgetting the recorded shift list turns a `CS3DerivationWithShifts` into a reflexive-transitive
`CS3Step` chain. -/
theorem CS3DerivationWithShifts.reflTransGen {S : Type*} [Ring S] [LinearOrder S]
    {F F' : Multiset (Multiset S)} {εs : List S}
    (h : CS3DerivationWithShifts F εs F') : Relation.ReflTransGen CS3Step F F' := by
  induction h with
  | refl => exact .refl
  | join Γ₁ Γ₂ R _ _ ih => exact .head (.join Γ₁ Γ₂ R) ih
  | rule_ii R _ hr hε _ ih => exact .head (.rule_ii R hr hε) ih
  | rule_iii R _ hr ha hε _ ih => exact .head (.rule_iii R hr ha hε) ih

/-- Concatenating two `CS3DerivationWithShifts` derivations appends their recorded shift lists. -/
theorem CS3DerivationWithShifts.trans {S : Type*} [Ring S] [LinearOrder S]
    {F₁ F₂ F₃ : Multiset (Multiset S)} {εs₁ εs₂ : List S}
    (h₁ : CS3DerivationWithShifts F₁ εs₁ F₂) (h₂ : CS3DerivationWithShifts F₂ εs₂ F₃) :
    CS3DerivationWithShifts F₁ (εs₁ ++ εs₂) F₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | join Γ₁ Γ₂ R _ _ ih => exact .join Γ₁ Γ₂ R _ (ih h₂)
  | rule_ii R _ hr hε _ ih => exact .rule_ii R _ hr hε (ih h₂)
  | rule_iii R _ hr ha hε _ ih => exact .rule_iii R _ hr ha hε (ih h₂)

/-- Every shift recorded by `CS3DerivationWithShifts` is strictly positive. -/
theorem CS3DerivationWithShifts.pos_of_mem {S : Type*} [Ring S] [LinearOrder S]
    {F F' : Multiset (Multiset S)} {εs : List S}
    (h : CS3DerivationWithShifts F εs F') {ε : S} (hε_mem : ε ∈ εs) : 0 < ε := by
  induction h with
  | refl => cases hε_mem
  | join _ _ _ _ _ ih => exact ih hε_mem
  | rule_ii _ _ _ hε _ ih =>
    rcases List.mem_cons.mp hε_mem with rfl | hmem
    exacts [hε, ih hmem]
  | rule_iii _ _ _ _ hε _ ih =>
    rcases List.mem_cons.mp hε_mem with rfl | hmem
    exacts [hε, ih hmem]

/-- Equivalence between `Relation.ReflTransGen CS3Step` and existence of a shift-tracked
`CS3DerivationWithShifts`. -/
theorem reflTransGen_cs3Step_iff_exists_cs3DerivationWithShifts
    {S : Type*} [Ring S] [LinearOrder S] (F F' : Multiset (Multiset S)) :
    Relation.ReflTransGen CS3Step F F' ↔ ∃ εs : List S, CS3DerivationWithShifts F εs F' := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.reflTransGen⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .refl F'⟩
  | head hstep _ ih =>
    obtain ⟨εs, hrest⟩ := ih
    cases hstep with
    | join Γ₁ Γ₂ R => exact ⟨εs, .join Γ₁ Γ₂ R _ hrest⟩
    | rule_ii R hr hε => exact ⟨_ :: εs, .rule_ii R _ hr hε hrest⟩
    | rule_iii R hr ha hε => exact ⟨_ :: εs, .rule_iii R _ hr ha hε hrest⟩

/-- A multiset `Λ` over `S` is `C_{S,3}`-realizable if and only if `{Λ}` is derivable from
`Λ.card` copies of `{0}` via `CS3DerivationWithShifts` for some list `εs` of shift parameters. -/
theorem isCS3Realizable_iff_exists_cs3DerivationWithShifts
    {S : Type*} [Ring S] [LinearOrder S] (Λ : Multiset S) :
    IsCS3Realizable Λ ↔
      ∃ εs : List S, CS3DerivationWithShifts (Multiset.replicate Λ.card {0}) εs {Λ} := by
  rw [isCS3Realizable_def, reflTransGen_cs3Step_iff_exists_cs3DerivationWithShifts]

/-- Nonnegative integer least common multiple of a list of integers, computed as the natural-number
`lcm` of absolute values (defaulting to `1` on the empty list). -/
def posIntListLcm (xs : List ℤ) : ℤ :=
  ↑(xs.foldr (fun a acc ↦ Nat.lcm a.natAbs acc) 1)

theorem posIntListLcm_def (xs : List ℤ) :
    posIntListLcm xs = ↑(xs.foldr (fun a acc ↦ Nat.lcm a.natAbs acc) 1) := by rfl

@[simp, grind =] theorem posIntListLcm_nil : posIntListLcm [] = 1 := by rfl

@[simp, grind =] theorem posIntListLcm_cons (a : ℤ) (xs : List ℤ) :
    posIntListLcm (a :: xs) =
      ↑(Nat.lcm a.natAbs (xs.foldr (fun b acc ↦ Nat.lcm b.natAbs acc) 1)) := by rfl

/-- If every integer in `xs` is nonzero, then `posIntListLcm xs` is strictly positive. -/
theorem posIntListLcm_pos {xs : List ℤ} (hxs : ∀ a ∈ xs, a ≠ 0) : 0 < posIntListLcm xs := by
  rw [posIntListLcm_def]
  suffices hnat : 0 < xs.foldr (fun a acc ↦ Nat.lcm a.natAbs acc) 1 from
    Int.natCast_pos.mpr hnat
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons a xs ih =>
    simp only [List.foldr_cons]
    exact Nat.lcm_pos (Int.natAbs_pos.mpr (hxs a List.mem_cons_self))
      (ih fun b hb ↦ hxs b (List.mem_cons_of_mem a hb))

/-- Every element of `xs` divides `posIntListLcm xs`. -/
theorem dvd_posIntListLcm {xs : List ℤ} {a : ℤ} (ha : a ∈ xs) : a ∣ posIntListLcm xs := by
  rw [posIntListLcm_def]
  refine Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr ?_)
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih hmem) (Nat.dvd_lcm_right _ _)

/-- `posIntListLcm xs` divides any integer divisible by every element of `xs`. -/
theorem posIntListLcm_dvd {xs : List ℤ} {k : ℤ} (hk : ∀ a ∈ xs, a ∣ k) :
    posIntListLcm xs ∣ k := by
  rw [posIntListLcm_def]
  refine Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr ?_)
  induction xs with
  | nil => exact Nat.one_dvd _
  | cons a xs ih =>
    simp only [List.foldr_cons]
    have ha_nat : a.natAbs ∣ k.natAbs :=
      Int.natAbs_dvd_natAbs.mpr (hk a List.mem_cons_self)
    exact Nat.lcm_dvd ha_nat (ih fun b hb ↦ hk b (List.mem_cons_of_mem a hb))

/-- Monotonicity of `posIntListLcm` with respect to list membership inclusion (as divisibility). -/
theorem posIntListLcm_dvd_of_subset {xs ys : List ℤ} (hsub : ∀ a ∈ xs, a ∈ ys) :
    posIntListLcm xs ∣ posIntListLcm ys :=
  posIntListLcm_dvd fun a ha ↦ dvd_posIntListLcm (hsub a ha)

private def liftQ (q : ℤ) (x : ℚ) : ℤ := ((q : ℚ) * x).num

private def IsIntAfterMul (q : ℤ) (x : ℚ) : Prop :=
  (liftQ q x : ℚ) = (q : ℚ) * x

private lemma isIntAfterMul_of_int_eq {q z : ℤ} {x : ℚ} (hz : (z : ℚ) = (q : ℚ) * x) :
    liftQ q x = z ∧ IsIntAfterMul q x := by
  have hnum : liftQ q x = z := by simp [liftQ, ← hz]
  exact ⟨hnum, by rw [IsIntAfterMul, hnum, hz]⟩

private lemma isIntAfterMul_zero (q : ℤ) : liftQ q 0 = 0 ∧ IsIntAfterMul q 0 :=
  isIntAfterMul_of_int_eq (by simp)

private lemma isIntAfterMul_add {q : ℤ} {x y : ℚ}
    (hx : IsIntAfterMul q x) (hy : IsIntAfterMul q y) :
    liftQ q (x + y) = liftQ q x + liftQ q y ∧ IsIntAfterMul q (x + y) :=
  isIntAfterMul_of_int_eq (by push_cast; rw [hx, hy, mul_add])

private lemma isIntAfterMul_sub {q : ℤ} {x y : ℚ}
    (hx : IsIntAfterMul q x) (hy : IsIntAfterMul q y) :
    liftQ q (x - y) = liftQ q x - liftQ q y ∧ IsIntAfterMul q (x - y) :=
  isIntAfterMul_of_int_eq (by push_cast; rw [hx, hy, mul_sub])

private lemma isIntAfterMul_mul_left {k q : ℤ} {x : ℚ} (hx : IsIntAfterMul q x) :
    liftQ (k * q) x = k * liftQ q x ∧ IsIntAfterMul (k * q) x :=
  isIntAfterMul_of_int_eq (by push_cast; rw [hx, mul_assoc])

private lemma liftQ_pos {q : ℤ} (hq : 0 < q) {ε : ℚ} (hε_int : IsIntAfterMul q ε) (hε : 0 < ε) :
    0 < liftQ q ε := by
  have h : (0 : ℚ) < (liftQ q ε : ℚ) := by
    rw [hε_int]; exact mul_pos (Int.cast_pos.mpr hq) hε
  exact_mod_cast h

private lemma liftQ_nonpos {q : ℤ} (hq : 0 < q) {a : ℚ} (ha_int : IsIntAfterMul q a)
    (ha : a ≤ 0) : liftQ q a ≤ 0 := by
  have hq0 : (0 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.le
  have h : (liftQ q a : ℚ) ≤ 0 := by
    rw [ha_int]; exact mul_nonpos_of_nonneg_of_nonpos hq0 ha
  exact_mod_cast h

private lemma liftQ_neg {q : ℤ} (hq : 0 < q) {a : ℚ} (ha_int : IsIntAfterMul q a)
    (ha : a < 0) : liftQ q a < 0 := by
  have h : (liftQ q a : ℚ) < 0 := by
    rw [ha_int]; exact mul_neg_of_pos_of_neg (Int.cast_pos.mpr hq) ha
  exact_mod_cast h

private lemma liftQ_nonneg {q : ℤ} (hq : 0 < q) {a : ℚ} (ha_int : IsIntAfterMul q a)
    (ha : 0 ≤ a) : 0 ≤ liftQ q a := by
  have hq0 : (0 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.le
  have h : (0 : ℚ) ≤ (liftQ q a : ℚ) := by
    rw [ha_int]; exact mul_nonneg hq0 ha
  exact_mod_cast h

private lemma liftQ_le {q : ℤ} (hq : 0 < q) {x y : ℚ}
    (hx_int : IsIntAfterMul q x) (hy_int : IsIntAfterMul q y) (hxy : x ≤ y) :
    liftQ q x ≤ liftQ q y := by
  have hq0 : (0 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq.le
  have h : (liftQ q x : ℚ) ≤ (liftQ q y : ℚ) := by
    rw [hx_int, hy_int]; exact mul_le_mul_of_nonneg_left hxy hq0
  exact_mod_cast h

private lemma isOrderedPerronRoot_liftQ {q : ℤ} (hq : 0 < q) {Γ : Multiset ℚ} {r : ℚ}
    (hr : IsOrderedPerronRoot Γ r) (hΓ : ∀ x ∈ Γ, IsIntAfterMul q x) :
    IsOrderedPerronRoot (Γ.map (liftQ q)) (liftQ q r) := by
  rw [← isOrderedPerronRoot_map_iff_of_strictMono
    (f := Int.castRingHom ℚ) strictMono_intCast_rat]
  have hmap : (Γ.map (liftQ q)).map (Int.castRingHom ℚ) = Γ.map ((q : ℚ) * ·) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x hx ↦ hΓ x hx
  have hr_eq : (Int.castRingHom ℚ) (liftQ q r) = (q : ℚ) * r :=
    hΓ r ((isOrderedPerronRoot_def _ _).mp hr).1
  rw [hmap, hr_eq]
  exact hr.smul_pos (Int.cast_pos.mpr hq)

private lemma int_mul_ediv_cast_rat {num den q : ℤ} (hden : den ≠ 0) (hdvd : den ∣ q) :
    ((num * (q / den) : ℤ) : ℚ) = (q : ℚ) * ((num : ℚ) / (den : ℚ)) := by
  rcases hdvd with ⟨k, rfl⟩
  rw [Int.mul_ediv_cancel_left k hden]
  have hdenQ : (den : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hden
  push_cast
  field_simp [hdenQ]

private lemma cs3DerivationWithShifts_liftQ {q : ℤ} (hq : 0 < q)
    {F₀ F_r : Multiset (Multiset ℚ)} {εs : List ℚ}
    (hderiv : CS3DerivationWithShifts F₀ εs F_r)
    (hF₀ : ∀ Γ ∈ F₀, ∀ x ∈ Γ, IsIntAfterMul q x)
    (hεs : ∀ ε ∈ εs, IsIntAfterMul q ε) :
    (∀ Γ ∈ F_r, ∀ x ∈ Γ, IsIntAfterMul q x) ∧
      CS3DerivationWithShifts (F₀.map (Multiset.map (liftQ q))) (εs.map (liftQ q))
        (F_r.map (Multiset.map (liftQ q))) := by
  induction hderiv with
  | refl F =>
    exact ⟨hF₀, .refl _⟩
  | join Γ₁ Γ₂ R F' _ ih =>
    have hF₁ : ∀ Γ ∈ (Γ₁ + Γ₂) ::ₘ R, ∀ x ∈ Γ, IsIntAfterMul q x := by
      intro Γ hΓ x hx
      rcases Multiset.mem_cons.mp hΓ with rfl | hR
      · rcases Multiset.mem_add.mp hx with hx₁ | hx₂
        · exact hF₀ Γ₁ (Multiset.mem_cons_self _ _) x hx₁
        · exact hF₀ Γ₂ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) x hx₂
      · exact hF₀ Γ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR)) x hx
    obtain ⟨hF', hstep'⟩ := ih hF₁ hεs
    refine ⟨hF', ?_⟩
    simp only [Multiset.map_cons, Multiset.map_add] at hstep' ⊢
    exact .join (Γ₁.map (liftQ q)) (Γ₂.map (liftQ q)) (R.map (Multiset.map (liftQ q))) _ hstep'
  | @rule_ii r ε Δ R F' εs' hr hε _ ih =>
    have hhead := hF₀ (r ::ₘ Δ) (Multiset.mem_cons_self _ _)
    have hr_int : IsIntAfterMul q r := hhead r (Multiset.mem_cons_self _ _)
    have hε_int : IsIntAfterMul q ε := hεs ε List.mem_cons_self
    obtain ⟨hrε_eq, hrε_int⟩ := isIntAfterMul_add hr_int hε_int
    have hF₁ : ∀ Γ ∈ ((r + ε) ::ₘ Δ) ::ₘ R, ∀ x ∈ Γ, IsIntAfterMul q x := by
      intro Γ hΓ x hx
      rcases Multiset.mem_cons.mp hΓ with rfl | hR
      · rcases Multiset.mem_cons.mp hx with rfl | hxΔ
        · exact hrε_int
        · exact hhead x (Multiset.mem_cons_of_mem hxΔ)
      · exact hF₀ Γ (Multiset.mem_cons_of_mem hR) x hx
    obtain ⟨hF', hstep'⟩ := ih hF₁ (fun e he ↦ hεs e (List.mem_cons_of_mem ε he))
    refine ⟨hF', ?_⟩
    have hr' : IsOrderedPerronRoot (liftQ q r ::ₘ Δ.map (liftQ q)) (liftQ q r) := by
      simpa using isOrderedPerronRoot_liftQ hq hr hhead
    have hε' : 0 < liftQ q ε := liftQ_pos hq hε_int hε
    simp only [Multiset.map_cons, hrε_eq, List.map_cons] at hstep' ⊢
    exact .rule_ii _ _ hr' hε' hstep'
  | @rule_iii r a ε Δ R F' εs' hr ha hε _ ih =>
    have hhead := hF₀ (r ::ₘ a ::ₘ Δ) (Multiset.mem_cons_self _ _)
    have hr_int : IsIntAfterMul q r := hhead r (Multiset.mem_cons_self _ _)
    have ha_int : IsIntAfterMul q a :=
      hhead a (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have hε_int : IsIntAfterMul q ε := hεs ε List.mem_cons_self
    obtain ⟨hrε_eq, hrε_int⟩ := isIntAfterMul_add hr_int hε_int
    obtain ⟨haε_eq, haε_int⟩ := isIntAfterMul_sub ha_int hε_int
    have hF₁ : ∀ Γ ∈ ((r + ε) ::ₘ (a - ε) ::ₘ Δ) ::ₘ R, ∀ x ∈ Γ, IsIntAfterMul q x := by
      intro Γ hΓ x hx
      rcases Multiset.mem_cons.mp hΓ with rfl | hR
      · rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact hrε_int
        · rcases Multiset.mem_cons.mp hx' with rfl | hxΔ
          · exact haε_int
          · exact hhead x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hxΔ))
      · exact hF₀ Γ (Multiset.mem_cons_of_mem hR) x hx
    obtain ⟨hF', hstep'⟩ := ih hF₁ (fun e he ↦ hεs e (List.mem_cons_of_mem ε he))
    refine ⟨hF', ?_⟩
    have hr' : IsOrderedPerronRoot
        (liftQ q r ::ₘ liftQ q a ::ₘ Δ.map (liftQ q)) (liftQ q r) := by
      simpa using isOrderedPerronRoot_liftQ hq hr hhead
    have ha' : liftQ q a ≤ 0 := liftQ_nonpos hq ha_int ha
    have hε' : 0 < liftQ q ε := liftQ_pos hq hε_int hε
    simp only [Multiset.map_cons, hrε_eq, haε_eq, List.map_cons] at hstep' ⊢
    exact .rule_iii _ _ hr' ha' hε' hstep'

/-- Clearing denominators by the least common multiple `q` of all entry denominators `α` and all
rule-(ii)/(iii) shift denominators `β` scales a `CS3DerivationWithShifts`-realized rational
multiset `{lam i / α i}` into the `C_{ℤ,3}`-realizable integer multiset `{lam i * (q / α i)}`. -/
theorem isCZ3Realizable_lcm_mul_of_cs3DerivationWithShifts
    {n s : ℕ} {lam α : Fin n → ℤ} (hα : ∀ i, α i ≠ 0)
    {μ β : Fin s → ℤ} (hβ : ∀ k, β k ≠ 0)
    (hderiv : CS3DerivationWithShifts
      (Multiset.replicate n {(0 : ℚ)})
      (List.ofFn fun k ↦ (μ k : ℚ) / (β k : ℚ))
      {(List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) : Multiset ℚ)}) :
    let q : ℤ := posIntListLcm (List.ofFn α ++ List.ofFn β)
    let Λ' : Multiset ℤ := (List.ofFn (fun i ↦ lam i * (q / α i)) : Multiset ℤ)
    Λ'.map ((↑) : ℤ → ℚ) =
        (List.ofFn (fun i ↦ (q : ℚ) * ((lam i : ℚ) / (α i : ℚ))) : Multiset ℚ) ∧
      IsCZ3Realizable Λ' := by
  intro q Λ'
  have hne : ∀ a ∈ List.ofFn α ++ List.ofFn β, a ≠ 0 := by
    intro a ha
    rcases List.mem_append.mp ha with haα | haβ
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp haα; exact hα i
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp haβ; exact hβ k
  have hq : 0 < q := posIntListLcm_pos hne
  have hα_dvd : ∀ i : Fin n, α i ∣ q := fun i ↦
    dvd_posIntListLcm (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hβ_dvd : ∀ k : Fin s, β k ∣ q := fun k ↦
    dvd_posIntListLcm (List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩))
  have hcast : ∀ i : Fin n,
      ((lam i * (q / α i) : ℤ) : ℚ) = (q : ℚ) * ((lam i : ℚ) / (α i : ℚ)) :=
    fun i ↦ int_mul_ediv_cast_rat (hα i) (hα_dvd i)
  have hmap_eq : Λ'.map ((↑) : ℤ → ℚ) =
      (List.ofFn (fun i ↦ (q : ℚ) * ((lam i : ℚ) / (α i : ℚ))) : Multiset ℚ) := by
    simp only [Λ', Multiset.map_coe, List.map_ofFn]
    exact congrArg Multiset.ofList (congrArg List.ofFn (funext hcast))
  have hF₀ : ∀ Γ ∈ (Multiset.replicate n {(0 : ℚ)} : Multiset (Multiset ℚ)),
      ∀ x ∈ Γ, IsIntAfterMul q x := by
    intro Γ hΓ x hx
    rw [Multiset.eq_of_mem_replicate hΓ] at hx
    rw [Multiset.mem_singleton.mp hx]
    exact (isIntAfterMul_zero q).2
  have hεs : ∀ ε ∈ List.ofFn (fun k ↦ (μ k : ℚ) / (β k : ℚ)), IsIntAfterMul q ε := by
    intro ε hε
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hε
    exact (isIntAfterMul_of_int_eq (int_mul_ediv_cast_rat (hβ k) (hβ_dvd k))).2
  obtain ⟨_, hderivZ⟩ := cs3DerivationWithShifts_liftQ hq hderiv hF₀ hεs
  have hinit : (Multiset.replicate n {(0 : ℚ)}).map (Multiset.map (liftQ q)) =
      Multiset.replicate n {(0 : ℤ)} := by
    simp [(isIntAfterMul_zero q).1]
  have htarget :
      ((List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) : Multiset ℚ).map (liftQ q)) = Λ' := by
    simp only [Λ', Multiset.map_coe, List.map_ofFn]
    exact congrArg Multiset.ofList
      (congrArg List.ofFn (funext fun i ↦ (isIntAfterMul_of_int_eq (hcast i)).1))
  simp only [hinit, Multiset.map_singleton, htarget] at hderivZ
  have hcard : Λ'.card = n := by simp [Λ']
  have hCS3 : IsCS3Realizable Λ' := by
    rw [isCS3Realizable_def, hcard]
    exact hderivZ.reflTransGen
  exact ⟨hmap_eq, isCS3Realizable_int_iff_isCZ3Realizable.mp hCS3⟩

/-- Existential form of denominator-and-shift LCM clearing from `C_{ℚ,3}` to `C_{ℤ,3}`. -/
theorem exists_isCZ3Realizable_lcm_mul_of_cs3DerivationWithShifts
    {n s : ℕ} {lam α : Fin n → ℤ} (hα : ∀ i, α i ≠ 0)
    {μ β : Fin s → ℤ} (hβ : ∀ k, β k ≠ 0)
    (hderiv : CS3DerivationWithShifts
      (Multiset.replicate n {(0 : ℚ)})
      (List.ofFn fun k ↦ (μ k : ℚ) / (β k : ℚ))
      {(List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) : Multiset ℚ)}) :
    let q : ℤ := posIntListLcm (List.ofFn α ++ List.ofFn β)
    ∃ Λ' : Multiset ℤ,
      Λ'.map ((↑) : ℤ → ℚ) =
          (List.ofFn (fun i ↦ (q : ℚ) * ((lam i : ℚ) / (α i : ℚ))) : Multiset ℚ) ∧
        IsCZ3Realizable Λ' := by
  intro q
  exact ⟨_, isCZ3Realizable_lcm_mul_of_cs3DerivationWithShifts hα hβ hderiv⟩

/-- Every `C_{ℚ,3}`-realizable rational multiset `Λ` admits a positive integer `q > 0` such that
`q • Λ` is the cast of a `C_{ℤ,3}`-realizable integer multiset `Λ'`. -/
theorem IsCS3Realizable.exists_pos_mul_isCZ3Realizable {Λ : Multiset ℚ}
    (hΛ : IsCS3Realizable Λ) :
    ∃ (q : ℤ) (Λ' : Multiset ℤ),
      0 < q ∧ Λ'.map ((↑) : ℤ → ℚ) = Λ.map ((q : ℚ) * ·) ∧ IsCZ3Realizable Λ' := by
  obtain ⟨εs, hderiv⟩ := (isCS3Realizable_iff_exists_cs3DerivationWithShifts Λ).mp hΛ
  let l : List ℚ := Λ.toList
  have hl_coe : (l : Multiset ℚ) = Λ := Multiset.coe_toList Λ
  have hl_len : l.length = Λ.card := Multiset.length_toList Λ
  let lam : Fin l.length → ℤ := fun i ↦ l[i].num
  let α : Fin l.length → ℤ := fun i ↦ l[i].den
  let μ : Fin εs.length → ℤ := fun k ↦ εs[k].num
  let β : Fin εs.length → ℤ := fun k ↦ εs[k].den
  have hα : ∀ i, α i ≠ 0 := fun i ↦ Int.natCast_ne_zero.mpr l[i].den_nz
  have hβ : ∀ k, β k ≠ 0 := fun k ↦ Int.natCast_ne_zero.mpr εs[k].den_nz
  have hΛ_ofFn : (List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) : Multiset ℚ) = Λ := by
    have hlist : List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) = l := by
      simp [lam, α, Rat.num_div_den]
    rw [hlist, hl_coe]
  have hεs_ofFn : List.ofFn (fun k ↦ (μ k : ℚ) / (β k : ℚ)) = εs := by
    simp [μ, β, Rat.num_div_den]
  have hderiv' : CS3DerivationWithShifts
      (Multiset.replicate l.length {(0 : ℚ)})
      (List.ofFn fun k ↦ (μ k : ℚ) / (β k : ℚ))
      {(List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) : Multiset ℚ)} := by
    rw [← hl_len, ← hεs_ofFn, ← hΛ_ofFn] at hderiv
    exact hderiv
  let q : ℤ := posIntListLcm (List.ofFn α ++ List.ofFn β)
  have hq : 0 < q := posIntListLcm_pos fun a ha ↦ by
    rcases List.mem_append.mp ha with haα | haβ
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp haα; exact hα i
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp haβ; exact hβ k
  obtain ⟨hmap, hCZ3⟩ := isCZ3Realizable_lcm_mul_of_cs3DerivationWithShifts hα hβ hderiv'
  refine ⟨q, _, hq, ?_, hCZ3⟩
  have hscaled :
      (List.ofFn (fun i ↦ (q : ℚ) * ((lam i : ℚ) / (α i : ℚ))) : Multiset ℚ) =
        Λ.map ((q : ℚ) * ·) := by
    rw [← hΛ_ofFn, Multiset.map_coe, List.map_ofFn, Function.comp_def]
  exact hmap.trans hscaled

private def IntCleared6 (Γ : Multiset ℚ) : Prop :=
  ∃ q : ℤ, 0 < q ∧ (∀ x ∈ Γ, IsIntAfterMul q x) ∧ IsCS6Realizable (Γ.map (liftQ q))

private lemma intCleared6_mul {k q : ℤ} (hk : 0 < k) {Γ : Multiset ℚ}
    (hΓ : ∀ x ∈ Γ, IsIntAfterMul q x) (hCS6 : IsCS6Realizable (Γ.map (liftQ q))) :
    (∀ x ∈ Γ, IsIntAfterMul (k * q) x) ∧ IsCS6Realizable (Γ.map (liftQ (k * q))) := by
  refine ⟨fun x hx ↦ (isIntAfterMul_mul_left (hΓ x hx)).2, ?_⟩
  have hmap : Γ.map (liftQ (k * q)) = (Γ.map (liftQ q)).map (k * ·) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x hx ↦ (isIntAfterMul_mul_left (hΓ x hx)).1
  rw [hmap]
  exact hCS6.smul_pos hk

private lemma isIntAfterMul_rat_den (q₁ : ℤ) (ε : ℚ) :
    IsIntAfterMul ((ε.den : ℤ) * q₁) ε := by
  have hd_ne : (ε.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ε.den_nz
  refine (isIntAfterMul_of_int_eq (z := q₁ * ε.num) ?_).2
  calc
    ((q₁ * ε.num : ℤ) : ℚ) = (q₁ : ℚ) * (ε.num : ℚ) := by push_cast; rfl
    _ = (q₁ : ℚ) * ((ε.den : ℚ) * ((ε.num : ℚ) / (ε.den : ℚ))) := by
      congr 1; field_simp [hd_ne]
    _ = (((ε.den : ℤ) * q₁ : ℤ) : ℚ) * ε := by
      rw [Rat.num_div_den]; push_cast; ring

private lemma intCleared6_guo_step {r a ε a' : ℚ} {Δ : Multiset ℚ}
    (hr : IsOrderedPerronRoot (r ::ₘ a ::ₘ Δ) r) (hε : 0 < ε) (hrec : IntCleared6 (r ::ₘ a ::ₘ Δ))
    (ha' : ∀ {q : ℤ}, IsIntAfterMul q a → IsIntAfterMul q ε → IsIntAfterMul q a')
    (hstep : ∀ {q : ℤ}, 0 < q → (∀ x ∈ r ::ₘ a ::ₘ Δ, IsIntAfterMul q x) →
      IsIntAfterMul q ε →
      IsCS6Realizable (liftQ q r ::ₘ liftQ q a ::ₘ Δ.map (liftQ q)) →
      IsOrderedPerronRoot (liftQ q r ::ₘ liftQ q a ::ₘ Δ.map (liftQ q)) (liftQ q r) →
      0 < liftQ q ε →
      IsCS6Realizable ((liftQ q r + liftQ q ε) ::ₘ liftQ q a' ::ₘ Δ.map (liftQ q))) :
    IntCleared6 ((r + ε) ::ₘ a' ::ₘ Δ) := by
  obtain ⟨q₁, hq₁, hΓ, hCS⟩ := hrec
  have hd : 0 < (ε.den : ℤ) := Int.natCast_pos.mpr ε.den_pos
  obtain ⟨hΓ', hCS'⟩ := intCleared6_mul hd hΓ hCS
  let q : ℤ := (ε.den : ℤ) * q₁
  have hq : 0 < q := mul_pos hd hq₁
  have hr_int : IsIntAfterMul q r := hΓ' r (Multiset.mem_cons_self _ _)
  have ha_int : IsIntAfterMul q a :=
    hΓ' a (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hε_int : IsIntAfterMul q ε := isIntAfterMul_rat_den q₁ ε
  obtain ⟨hrε_eq, hrε_int⟩ := isIntAfterMul_add hr_int hε_int
  have ha'_int : IsIntAfterMul q a' := ha' ha_int hε_int
  refine ⟨q, hq, fun x hx ↦ ?_, ?_⟩
  · rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact hrε_int
    · rcases Multiset.mem_cons.mp hx' with rfl | hxΔ
      exacts [ha'_int, hΓ' x (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hxΔ))]
  · simp only [Multiset.map_cons, hrε_eq] at hCS' ⊢
    exact hstep hq hΓ' hε_int hCS'
      (by simpa using isOrderedPerronRoot_liftQ hq hr hΓ') (liftQ_pos hq hε_int hε)

/-- Every `C_{ℚ,6}`-realizable rational multiset `Λ` admits a positive integer `q > 0` such that
`q • Λ` is the cast of a `C_{ℤ,6}`-realizable integer multiset `Λ'`. -/
theorem IsCS6Realizable.exists_pos_mul_isCZ6Realizable {Λ : Multiset ℚ}
    (hΛ : IsCS6Realizable Λ) :
    ∃ (q : ℤ) (Λ' : Multiset ℤ),
      0 < q ∧ Λ'.map ((↑) : ℤ → ℚ) = Λ.map ((q : ℚ) * ·) ∧ IsCZ6Realizable Λ' := by
  have hclear : IntCleared6 Λ :=
    hΛ.induction_on (P := IntCleared6)
      ⟨1, Int.zero_lt_one,
        fun x hx ↦ by rw [Multiset.mem_singleton.mp hx]; exact (isIntAfterMul_zero 1).2,
        by simp [(isIntAfterMul_zero 1).1]⟩
      (fun _ _ ⟨q₁, hq₁, hΓ₁, hCS₁⟩ ⟨q₂, hq₂, hΓ₂, hCS₂⟩ ↦ by
        obtain ⟨hΓ₁', hCS₁'⟩ := intCleared6_mul hq₂ hΓ₁ hCS₁
        obtain ⟨hΓ₂', hCS₂'⟩ := intCleared6_mul hq₁ hΓ₂ hCS₂
        rw [mul_comm q₁ q₂] at hΓ₂' hCS₂'
        refine ⟨q₂ * q₁, mul_pos hq₂ hq₁, fun x hx ↦ ?_, ?_⟩
        · rcases Multiset.mem_add.mp hx with hx₁ | hx₂
          exacts [hΓ₁' x hx₁, hΓ₂' x hx₂]
        · rw [Multiset.map_add]; exact hCS₁'.add hCS₂')
      (fun {r ε Δ} _ hr hε ⟨q₁, hq₁, hΓ, hCS⟩ ↦ by
        have hd : 0 < (ε.den : ℤ) := Int.natCast_pos.mpr ε.den_pos
        obtain ⟨hΓ', hCS'⟩ := intCleared6_mul hd hΓ hCS
        let q : ℤ := (ε.den : ℤ) * q₁
        have hq : 0 < q := mul_pos hd hq₁
        have hr_int : IsIntAfterMul q r := hΓ' r (Multiset.mem_cons_self _ _)
        have hε_int : IsIntAfterMul q ε := isIntAfterMul_rat_den q₁ ε
        obtain ⟨hrε_eq, hrε_int⟩ := isIntAfterMul_add hr_int hε_int
        refine ⟨q, hq, fun x hx ↦ ?_, ?_⟩
        · rcases Multiset.mem_cons.mp hx with rfl | hxΔ
          exacts [hrε_int, hΓ' x (Multiset.mem_cons_of_mem hxΔ)]
        · simp only [Multiset.map_cons, hrε_eq] at hCS' ⊢
          exact hCS'.rule_ii (by simpa using isOrderedPerronRoot_liftQ hq hr hΓ')
            (liftQ_pos hq hε_int hε))
      (fun _ hr ha hε hrec ↦
        intCleared6_guo_step hr hε hrec (fun ha_i hε_i ↦ (isIntAfterMul_sub ha_i hε_i).2)
          fun hq hΓ' hε_i hCS' hr' hε' ↦ by
            have ha_i := hΓ' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
            rw [(isIntAfterMul_sub ha_i hε_i).1]
            exact hCS'.rule_iii hr' (liftQ_nonpos hq ha_i ha) hε')
      (fun _ hr ha hε hrec ↦
        intCleared6_guo_step hr hε hrec (fun ha_i hε_i ↦ (isIntAfterMul_sub ha_i hε_i).2)
          fun hq hΓ' hε_i hCS' hr' hε' ↦ by
            have ha_i := hΓ' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
            rw [(isIntAfterMul_sub ha_i hε_i).1]
            exact hCS'.rule_iv hr' (liftQ_le hq hε_i ha_i ha) hε')
      (fun {_ a ε _} _ hr ha habs hε hrec ↦
        intCleared6_guo_step hr hε hrec (fun ha_i hε_i ↦ (isIntAfterMul_add ha_i hε_i).2)
          fun {q} hq hΓ' hε_i hCS' hr' hε' ↦ by
            have ha_i := hΓ' a (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
            have ha' : liftQ q a < 0 := liftQ_neg hq ha_i ha
            have habs' : liftQ q ε ≤ |liftQ q a| := by
              rw [abs_of_neg ha']
              have hna := isIntAfterMul_of_int_eq (q := q) (z := -liftQ q a) (x := -a) (by
                push_cast; rw [ha_i, mul_neg])
              rw [← hna.1]
              exact liftQ_le hq hε_i hna.2 (by rwa [abs_of_neg ha] at habs)
            rw [(isIntAfterMul_add ha_i hε_i).1]
            exact hCS'.rule_v hr' ha' habs' hε')
      (fun _ hr ha hε hrec ↦
        intCleared6_guo_step hr hε hrec (fun ha_i hε_i ↦ (isIntAfterMul_add ha_i hε_i).2)
          fun hq hΓ' hε_i hCS' hr' hε' ↦ by
            have ha_i := hΓ' _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
            rw [(isIntAfterMul_add ha_i hε_i).1]
            exact hCS'.rule_vi hr' (liftQ_nonneg hq ha_i ha) hε')
  obtain ⟨q, hq, hΛ_int, hCS6⟩ := hclear
  refine ⟨q, Λ.map (liftQ q), hq, ?_, isCS6Realizable_int_iff_isCZ6Realizable.mp hCS6⟩
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun x hx ↦ hΛ_int x hx

/-! ### 3. Entry-Denominator-LCM Clearing and `C_{ℤ,3}` Homogeneous Descent Equivalence -/

/-- Unconditional sufficiency of denominator-LCM integer `C_{ℤ,3}`-realizability: if
`{lam i * (p / α i)}` is `C_{ℤ,3}`-realizable for `p = posIntListLcm (List.ofFn α)`, then
`{lam i / α i}` is `C_{ℚ,3}`-realizable. -/
theorem isCS3Realizable_of_isCZ3Realizable_lcm_mul {n : ℕ} {lam α : Fin n → ℤ}
    (hα : ∀ i, α i ≠ 0)
    (hZ : IsCZ3Realizable
      (List.ofFn (fun i ↦ lam i * (posIntListLcm (List.ofFn α) / α i)) : Multiset ℤ)) :
    IsCS3Realizable (List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) : Multiset ℚ) := by
  let p : ℤ := posIntListLcm (List.ofFn α)
  have hp : 0 < p := posIntListLcm_pos fun a ha ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact hα i
  have hpQ_ne : (p : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp.ne'
  have hdiv := isCS3Realizable_rat_div_of_isCZ3Realizable hZ hp
  have heq :
      List.ofFn (fun i ↦ ((lam i * (p / α i) : ℤ) : ℚ) / (p : ℚ)) =
        List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) :=
    congrArg List.ofFn (funext fun i ↦ by
      have hdvd : α i ∣ p := dvd_posIntListLcm (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [int_mul_ediv_cast_rat (hα i) hdvd, mul_div_cancel_left₀ _ hpQ_ne])
  rwa [heq] at hdiv

private lemma foldr_lcm_pos {s : Multiset ℕ} (hs : ∀ d ∈ s, 0 < d) :
    0 < s.foldr Nat.lcm 1 := by
  induction s using Multiset.induction_on with
  | empty => exact Nat.zero_lt_one
  | cons d s ih =>
    rw [Multiset.foldr_cons]
    exact Nat.lcm_pos (hs d (Multiset.mem_cons_self _ _))
      (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))

private lemma dvd_foldr_lcm {s : Multiset ℕ} {d : ℕ} (hd : d ∈ s) :
    d ∣ s.foldr Nat.lcm 1 := by
  induction s using Multiset.induction_on with
  | empty => cases hd
  | cons x s ih =>
    rw [Multiset.foldr_cons]
    rcases Multiset.mem_cons.mp hd with rfl | hmem
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih hmem) (Nat.dvd_lcm_right _ _)

private lemma foldr_lcm_eq_one_of_forall_eq_one {s : Multiset ℕ} (hs : ∀ d ∈ s, d = 1) :
    s.foldr Nat.lcm 1 = 1 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons d s ih =>
    rw [Multiset.foldr_cons, hs d (Multiset.mem_cons_self _ _),
      ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)]
    rfl

private lemma ratDen_lcm_mul_num_cast {Λ : Multiset ℚ} {x : ℚ} (hx : x ∈ Λ) :
    let p : ℕ := (Λ.map Rat.den).foldr Nat.lcm 1
    (((p : ℚ) * x).num : ℚ) = (p : ℚ) * x ∧
      ((p : ℚ) * x).num = x.num * ((p : ℤ) / (x.den : ℤ)) := by
  intro p
  have hdvd_nat : x.den ∣ p := dvd_foldr_lcm (Multiset.mem_map_of_mem Rat.den hx)
  have hdvd_int : (x.den : ℤ) ∣ (p : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_nat
  have hden_ne : (x.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr x.den_nz
  have hcast : ((x.num * ((p : ℤ) / (x.den : ℤ)) : ℤ) : ℚ) = ((p : ℤ) : ℚ) * x := by
    have h := int_mul_ediv_cast_rat (num := x.num) hden_ne hdvd_int
    simp only [Int.cast_natCast, Rat.num_div_den] at h ⊢
    exact h
  obtain ⟨hnum, hint⟩ := isIntAfterMul_of_int_eq (q := (p : ℤ)) hcast
  simp only [IsIntAfterMul, liftQ, Int.cast_natCast] at hnum hint
  exact ⟨hint, hnum⟩

/-- Unconditional sufficiency in reduced-denominator `Multiset ℚ` form: if scaling `Λ : Multiset ℚ`
by `p = (Λ.map Rat.den).foldr Nat.lcm 1` yields a `C_{ℤ,3}`-realizable integer multiset, then `Λ`
is `C_{ℚ,3}`-realizable. -/
theorem isCS3Realizable_of_isCZ3Realizable_ratDen_lcm_mul {Λ : Multiset ℚ}
    (hZ : IsCZ3Realizable
      (Λ.map fun x : ℚ ↦ ((((Λ.map Rat.den).foldr Nat.lcm 1 : ℕ) : ℚ) * x).num)) :
    IsCS3Realizable Λ := by
  let p : ℕ := (Λ.map Rat.den).foldr Nat.lcm 1
  have hp_nat : 0 < p := foldr_lcm_pos fun d hd ↦ by
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hd; exact x.den_pos
  have hp_int : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp_nat
  have hp_rat_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_nat.ne'
  have hdiv :
      IsCS3Realizable
        ((Λ.map fun x : ℚ ↦ ((p : ℚ) * x).num).map fun z : ℤ ↦ (z : ℚ) / ((p : ℤ) : ℚ)) :=
    hZ.div_int_pos hp_int
  have heq :
      ((Λ.map fun x : ℚ ↦ ((p : ℚ) * x).num).map
          fun z : ℤ ↦ (z : ℚ) / ((p : ℤ) : ℚ)) = Λ := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun x hx ↦ ?_).trans (Multiset.map_id' Λ)
    dsimp only [Function.comp_apply]
    rw [(ratDen_lcm_mul_num_cast hx).1, Int.cast_natCast, mul_div_cancel_left₀ x hp_rat_ne]
  rwa [heq] at hdiv

private lemma posIntListLcm_replicate_one (n : ℕ) :
    posIntListLcm (List.ofFn fun _ : Fin n ↦ (1 : ℤ)) = 1 := by
  rw [posIntListLcm_def]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons]
    simpa using ih

/-- Positive-integer homogeneous descent for `IsCZ3Realizable` (`IsCZ3Realizable (m • Λ) →
IsCZ3Realizable Λ` for all `m > 0`) is equivalent to the rational entry-denominator-LCM
characterization of `IsCS3Realizable` in tuple form. -/
theorem cz3_int_descent_iff_rat_lcm_conjecture :
    (∀ ⦃m : ℤ⦄, 0 < m → ∀ ⦃Λ : Multiset ℤ⦄, IsCZ3Realizable (Λ.map (m * ·)) →
      IsCZ3Realizable Λ) ↔
    ∀ (n : ℕ) (lam α : Fin n → ℤ), (∀ i, α i ≠ 0) →
      let p : ℤ := posIntListLcm (List.ofFn α)
      IsCS3Realizable (List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) : Multiset ℚ) ↔
        IsCZ3Realizable (List.ofFn (fun i ↦ lam i * (p / α i)) : Multiset ℤ) := by
  constructor
  · intro hDesc n lam α hα
    dsimp only
    let p : ℤ := posIntListLcm (List.ofFn α)
    refine ⟨fun hQ ↦ ?_, isCS3Realizable_of_isCZ3Realizable_lcm_mul hα⟩
    let Λ : Multiset ℚ := (List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) : Multiset ℚ)
    obtain ⟨εs, hderiv⟩ := (isCS3Realizable_iff_exists_cs3DerivationWithShifts Λ).mp hQ
    have hcard : Λ.card = n := by simp [Λ]
    let μ : Fin εs.length → ℤ := fun k ↦ εs[k].num
    let β : Fin εs.length → ℤ := fun k ↦ εs[k].den
    have hβ : ∀ k, β k ≠ 0 := fun k ↦ Int.natCast_ne_zero.mpr εs[k].den_nz
    have hεs_ofFn : List.ofFn (fun k ↦ (μ k : ℚ) / (β k : ℚ)) = εs := by
      simp [μ, β, Rat.num_div_den]
    have hderiv' : CS3DerivationWithShifts
        (Multiset.replicate n {(0 : ℚ)})
        (List.ofFn fun k ↦ (μ k : ℚ) / (β k : ℚ))
        {Λ} := by
      rwa [← hcard, hεs_ofFn]
    let q : ℤ := posIntListLcm (List.ofFn α ++ List.ofFn β)
    obtain ⟨_, hCZ3_q⟩ := isCZ3Realizable_lcm_mul_of_cs3DerivationWithShifts hα hβ hderiv'
    have hp_pos : 0 < p := posIntListLcm_pos fun a ha ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact hα i
    have hq_pos : 0 < q := posIntListLcm_pos fun a ha ↦ by
      rcases List.mem_append.mp ha with haα | haβ
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp haα; exact hα i
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp haβ; exact hβ k
    have hp_dvd_q : p ∣ q :=
      posIntListLcm_dvd_of_subset fun a ha ↦ List.mem_append_left _ ha
    rcases hp_dvd_q with ⟨m, hq_eq⟩
    have hm_pos : 0 < m := by
      rw [hq_eq] at hq_pos
      exact pos_of_mul_pos_right hq_pos hp_pos.le
    have hscale_eq :
        (List.ofFn (fun i ↦ lam i * (q / α i)) : Multiset ℤ) =
          (List.ofFn (fun i ↦ lam i * (p / α i)) : Multiset ℤ).map (m * ·) := by
      rw [Multiset.map_coe, List.map_ofFn]
      refine congrArg Multiset.ofList (congrArg List.ofFn (funext fun i ↦ ?_))
      have hα_dvd_p : α i ∣ p := dvd_posIntListLcm (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rcases hα_dvd_p with ⟨k_i, hp_eq⟩
      have hq_i : q / α i = k_i * m := by
        calc
          q / α i = (α i * (k_i * m)) / α i := by rw [hq_eq, hp_eq, mul_assoc]
          _ = k_i * m := Int.mul_ediv_cancel_left (k_i * m) (hα i)
      have hp_i : p / α i = k_i := by
        rw [hp_eq]
        exact Int.mul_ediv_cancel_left k_i (hα i)
      simp only [Function.comp_apply, hq_i, hp_i]
      ring
    rw [hscale_eq] at hCZ3_q
    exact hDesc hm_pos hCZ3_q
  · intro hConj m hm Λ hCZ3_m
    let l : List ℤ := Λ.toList
    have hl_coe : (l : Multiset ℤ) = Λ := Multiset.coe_toList Λ
    let lam : Fin l.length → ℤ := fun i ↦ l[i]
    let α : Fin l.length → ℤ := fun _ ↦ 1
    have hα : ∀ i, α i ≠ 0 := fun _ ↦ one_ne_zero
    have hp_one : posIntListLcm (List.ofFn α) = 1 := posIntListLcm_replicate_one l.length
    have hQ : IsCS3Realizable (Λ.map ((↑) : ℤ → ℚ)) := by
      have hdiv := hCZ3_m.div_int_pos hm
      have hm_ne : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm.ne'
      have heq :
          ((Λ.map (m * ·)).map fun x : ℤ ↦ (x : ℚ) / (m : ℚ)) = Λ.map ((↑) : ℤ → ℚ) := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun z _ ↦ ?_
        simp only [Function.comp_apply, Int.cast_mul, mul_div_cancel_left₀ _ hm_ne]
      rwa [heq] at hdiv
    have hQ_ofFn :
        (List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) : Multiset ℚ) = Λ.map ((↑) : ℤ → ℚ) := by
      rw [← hl_coe, Multiset.map_coe]
      congr 1
      simp [lam, α]
    have hZ_ofFn :
        (List.ofFn (fun i ↦ lam i * (posIntListLcm (List.ofFn α) / α i)) : Multiset ℤ) = Λ := by
      have hlist :
          List.ofFn (fun i ↦ lam i * (posIntListLcm (List.ofFn α) / α i)) = l := by
        rw [hp_one]; simp [lam, α]
      rw [hlist, hl_coe]
    have hiff := hConj l.length lam α hα
    dsimp only at hiff
    rw [hQ_ofFn, hZ_ofFn] at hiff
    exact hiff.mp hQ

/-- Reduced-denominator `Multiset ℚ` form of the descent equivalence: positive-integer homogeneous
descent for `IsCZ3Realizable` holds if and only if every rational multiset `Λ : Multiset ℚ` is
`C_{ℚ,3}`-realizable precisely when clearing `Λ` by `p = (Λ.map Rat.den).foldr Nat.lcm 1` yields a
`C_{ℤ,3}`-realizable integer multiset. -/
theorem cz3_int_descent_iff_ratDen_lcm_conjecture :
    (∀ ⦃m : ℤ⦄, 0 < m → ∀ ⦃Λ : Multiset ℤ⦄, IsCZ3Realizable (Λ.map (m * ·)) →
      IsCZ3Realizable Λ) ↔
    ∀ Λ : Multiset ℚ,
      let p : ℕ := (Λ.map Rat.den).foldr Nat.lcm 1
      IsCS3Realizable Λ ↔ IsCZ3Realizable (Λ.map fun x : ℚ ↦ ((p : ℚ) * x).num) := by
  constructor
  · intro hDesc Λ
    dsimp only
    let p : ℕ := (Λ.map Rat.den).foldr Nat.lcm 1
    refine ⟨fun hQ ↦ ?_, isCS3Realizable_of_isCZ3Realizable_ratDen_lcm_mul⟩
    let l : List ℚ := Λ.toList
    have hl_coe : (l : Multiset ℚ) = Λ := Multiset.coe_toList Λ
    let lam : Fin l.length → ℤ := fun i ↦ l[i].num
    let α : Fin l.length → ℤ := fun i ↦ l[i].den
    have hα : ∀ i, α i ≠ 0 := fun i ↦ Int.natCast_ne_zero.mpr l[i].den_nz
    have hΛ_ofFn : (List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) : Multiset ℚ) = Λ := by
      have hlist : List.ofFn (fun i ↦ (lam i : ℚ) / (α i : ℚ)) = l := by
        simp [lam, α, Rat.num_div_den]
      rw [hlist, hl_coe]
    have hp_eq : posIntListLcm (List.ofFn α) = (p : ℤ) := by
      rw [posIntListLcm_def]
      congr 1
      have hfold :
          (List.ofFn α).foldr (fun a acc ↦ Nat.lcm a.natAbs acc) 1 =
            (l.map Rat.den).foldr Nat.lcm 1 := by
        have hmap : (List.ofFn α).map Int.natAbs = l.map Rat.den := by
          simp [α, Function.comp_def]
        rw [← List.foldr_map, hmap]
      rw [hfold]
      change (l.map Rat.den).foldr Nat.lcm 1 = (Λ.map Rat.den).foldr Nat.lcm 1
      rw [← hl_coe, Multiset.map_coe, Multiset.coe_foldr]
    have hConj := cz3_int_descent_iff_rat_lcm_conjecture.mp hDesc l.length lam α hα
    dsimp only at hConj
    rw [hΛ_ofFn, hp_eq] at hConj
    have hZ := hConj.mp hQ
    have htarget :
        (List.ofFn (fun i ↦ lam i * ((p : ℤ) / α i)) : Multiset ℤ) =
          Λ.map (fun x : ℚ ↦ ((p : ℚ) * x).num) := by
      rw [← hl_coe, Multiset.map_coe]
      refine congrArg Multiset.ofList ?_
      refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
      have hi : i < l.length := by simpa using hi₂
      simp only [List.getElem_ofFn, List.getElem_map, lam, α]
      have hx_mem : l[i]'hi ∈ Λ := hl_coe ▸ List.getElem_mem hi
      exact (ratDen_lcm_mul_num_cast hx_mem).2.symm
    rwa [← htarget]
  · intro hConj m hm Δ hCZ3_m
    let Λ : Multiset ℚ := Δ.map ((↑) : ℤ → ℚ)
    have hQ : IsCS3Realizable Λ := by
      have hdiv := hCZ3_m.div_int_pos hm
      have hm_ne : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm.ne'
      have heq : ((Δ.map (m * ·)).map fun x : ℤ ↦ (x : ℚ) / (m : ℚ)) = Λ := by
        rw [Multiset.map_map]
        refine Multiset.map_congr rfl fun z _ ↦ ?_
        simp only [Function.comp_apply, Int.cast_mul, mul_div_cancel_left₀ _ hm_ne]
      rwa [heq] at hdiv
    have hp_one : (Λ.map Rat.den).foldr Nat.lcm 1 = 1 := by
      refine foldr_lcm_eq_one_of_forall_eq_one fun d hd ↦ ?_
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hd
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
      exact Rat.den_intCast z
    have hZ := (hConj Λ).mp hQ
    simp only [hp_one, Nat.cast_one, one_mul] at hZ
    have hΔ_eq : (Λ.map fun x : ℚ ↦ x.num) = Δ := by
      simp [Λ, Multiset.map_map, Function.comp_def]
    rwa [hΔ_eq] at hZ

/-- Reformulation of `Matrix.CompensationIntegerDescentConjecture` in terms of
`IsCZ6Realizable`. -/
theorem compensationIntegerDescentConjecture_iff_cz6_int_descent :
    Matrix.CompensationIntegerDescentConjecture ↔
      ∀ ⦃m : ℤ⦄, 0 < m → ∀ ⦃Λ : Multiset ℤ⦄, IsCZ6Realizable (Λ.map (m * ·)) →
        IsCZ6Realizable Λ := by
  rw [Matrix.compensationIntegerDescentConjecture_iff]
  refine ⟨fun h m hm Λ hZ ↦ ?_, fun h m hm Λ hC ↦ ?_⟩
  · exact isCS6Realizable_int_iff_isCZ6Realizable.mp
      (isCRealizable_iff_isCS6Realizable.mp
        (h hm (isCRealizable_iff_isCS6Realizable.mpr
          (isCS6Realizable_int_iff_isCZ6Realizable.mpr hZ))))
  · exact isCRealizable_iff_isCS6Realizable.mpr
      (isCS6Realizable_int_iff_isCZ6Realizable.mpr
        (h hm (isCS6Realizable_int_iff_isCZ6Realizable.mp
          (isCRealizable_iff_isCS6Realizable.mp hC))))

end Papers.arxiv_2401_07857
