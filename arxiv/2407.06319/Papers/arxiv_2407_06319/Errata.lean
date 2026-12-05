module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, Naufil Sakran,
   "Irreducible Unipotent Numerical Monoids", arXiv:2407.06319,
   https://arxiv.org/abs/2407.06319. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06319.Irreducibility
public import Papers.arxiv_2407_06319.OrderIdeals
public import Papers.arxiv_2407_06319.SubgroupErrata

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Disproofs and Counterexamples

This module proves machine-checked disproofs and explicit counterexamples (under standard Lean
axioms only) for every statement in Mahir Bilen Can and Naufil Sakran,
*Irreducible Unipotent Numerical Monoids*, `arXiv:2407.06319`, that fails literally as written,
together with joint non-vacuity checks confirming that all counterexample monoids inhabit
`IsUnipotentNumericalMonoid` on canonical `upperUnitriangularGroup (Fin n) ℤ` (closed-subgroup
counterexamples for `intro:T8` and proper-`S` `T:PF_Apery` live in `SubgroupErrata.lean` and are
included in `nonvacuity_errata_witnesses`).

## Main declarations

* `disproof_theorem_intro_T7_prime`: refutes Theorem `intro:T7'` (via `S_subtle1`).
* `disproof_theorem_intro_T7`: refutes Theorem `intro:T7` (via an irreducible non-symmetric,
  non-pseudo-symmetric unipotent numerical monoid in `U(3, ℕ)`).
* `disproof_prop_cube_volume`: refutes the Euclidean-volume identity `vol(Cube(C)) = 2 g(S)` in
  dimensions `2` and `3` (`F:S2`).
* `exists_counterexample_leftPseudoFrobenius_apery`,
  `exists_counterexample_rightPseudoFrobenius_apery`: refutes the unnumbered non-commutative
  one-sided Apéry theorem following `T:PF_Apery`.
* `disproof_example_E2_fundamental`: refutes unpunctured `U(n, ℕ)_k` being an ideal
  (`E2:fundamental`).
* `disproof_lemma_mingens_with_one`: refutes `L:mingens1` and `L:mingens2` when `1 ∈ I`.
* `disproof_cor_twoSidedApery_identity`: refutes the concluding corollary of `S:Apery` at `A = 1`.
* `disproof_properness_omissions`: refutes the degenerate improper `S = G(ℕ)` omissions in
  `S:Frobenius`, `intro:T6`, `intro:T2`, and `T:PF_Apery`, plus `A ∉ I*` vs `A ∉ I`.
* `disproof_example_E_subtleexample0_Fr`: shows `(1, 1, 2) ∈ F_r(S)` in `E:subtleexample0`.
* `nonvacuity_errata_witnesses`: joint non-vacuity verification for all counterexample monoids.
-/

public section

namespace Papers.arxiv_2407_06319

open Matrix TauCeti
open scoped Pointwise

/-! ### Private Rank-2 and Rank-3 Coordinate Helpers -/

private theorem entry_mul_fin2 (A B : upperUnitriangularGroup (Fin 2) ℤ) :
    entry (A * B) 0 1 = entry A 0 1 + entry B 0 1 := by
  rw [entry_mul_upper A B (by decide)]
  have hIoo : Finset.Ioo (0 : Fin 2) 1 = ∅ := by decide
  simp [hIoo]

private theorem entry_inv_fin2 (A : upperUnitriangularGroup (Fin 2) ℤ) :
    entry A⁻¹ 0 1 = -entry A 0 1 := by
  have h0 : entry (A * A⁻¹) 0 1 = 0 := by simp
  rw [entry_mul_fin2] at h0; linarith

private theorem ext_entry_fin2 {A B : upperUnitriangularGroup (Fin 2) ℤ}
    (h : entry A 0 1 = entry B 0 1) : A = B :=
  ext_entry fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h

private theorem mem_unipotentNatMonoid_fin2 {A : upperUnitriangularGroup (Fin 2) ℤ} :
    A ∈ unipotentNatMonoid 2 ↔ 0 ≤ entry A 0 1 := by
  rw [mem_unipotentNatMonoid_iff_lt]
  exact ⟨fun h ↦ h 0 1 (by decide), fun h i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact h⟩

private theorem eq_one_iff_fin2 {A : upperUnitriangularGroup (Fin 2) ℤ} :
    A = 1 ↔ entry A 0 1 = 0 :=
  ⟨fun h ↦ by subst h; simp, fun h ↦ ext_entry_fin2 (by simpa using h)⟩

private theorem pow_elemMatrix01_fin2_entry (k : ℕ) :
    entry (elemMatrix (0 : Fin 2) 1 (by decide) ^ k) 0 1 = (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, entry_mul_fin2, ih, entry_elemMatrix]; norm_num

private theorem fin2_mem_parabolic (A : upperUnitriangularGroup (Fin 2) ℤ) :
    A ∈ parabolicSubgroup 2 :=
  mem_parabolicSubgroup.mpr fun i j hi hij ↦ by
    exfalso; have := i.2; have := j.2; have : i.1 < j.1 := hij; omega

private noncomputable def u3 (a b c : ℤ) : upperUnitriangularGroup (Fin 3) ℤ :=
  ofMatrix !![1, a, b; 0, 1, c; 0, 0, 1] (by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ by fin_cases i <;> rfl⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | rfl)

private theorem entry_u3_01 (a b c : ℤ) : entry (u3 a b c) 0 1 = a := by simp [u3]
private theorem entry_u3_02 (a b c : ℤ) : entry (u3 a b c) 0 2 = b := by simp [u3]
private theorem entry_u3_12 (a b c : ℤ) : entry (u3 a b c) 1 2 = c := by simp [u3]

private theorem eq_u3 (A : upperUnitriangularGroup (Fin 3) ℤ) :
    A = u3 (entry A 0 1) (entry A 0 2) (entry A 1 2) :=
  ext_entry fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [entry_u3_01, entry_u3_02, entry_u3_12]

private theorem u3_inj (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    u3 a₁ b₁ c₁ = u3 a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨fun h ↦ ⟨by simpa [entry_u3_01] using congrArg (fun M ↦ entry M 0 1) h,
      by simpa [entry_u3_02] using congrArg (fun M ↦ entry M 0 2) h,
      by simpa [entry_u3_12] using congrArg (fun M ↦ entry M 1 2) h⟩,
    fun ⟨h1, h2, h3⟩ ↦ by subst h1 h2 h3; rfl⟩

private theorem u3_one : u3 0 0 0 = 1 :=
  ext_entry fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [entry_u3_01, entry_u3_02, entry_u3_12]

private theorem u3_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    u3 a₁ b₁ c₁ * u3 a₂ b₂ c₂ = u3 (a₁ + a₂) (b₁ + b₂ + a₁ * c₂) (c₁ + c₂) :=
  ext_entry fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (rw [entry_mul]; simp [u3, Fin.sum_univ_three]; ring)

private theorem u3_nat_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    u3 a₁ b₁ c₁ * u3 a₂ b₂ c₂ =
      u3 ((a₁ + a₂ : ℕ) : ℤ) ((b₁ + b₂ + a₁ * c₂ : ℕ) : ℤ) ((c₁ + c₂ : ℕ) : ℤ) := by
  rw [u3_mul]; push_cast; rfl

private theorem u3_mem_unipotentNatMonoid_iff (a b c : ℤ) :
    u3 a b c ∈ unipotentNatMonoid 3 ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := by
  rw [mem_unipotentNatMonoid_iff_lt]
  refine ⟨fun h ↦ ⟨by simpa [entry_u3_01] using h 0 1 (by decide),
      by simpa [entry_u3_02] using h 0 2 (by decide),
      by simpa [entry_u3_12] using h 1 2 (by decide)⟩,
    fun ⟨ha, hb, hc⟩ i j hij ↦ by fin_cases i <;> fin_cases j <;>
      simp_all [entry_u3_01, entry_u3_02, entry_u3_12]⟩

private theorem u3_mem_fundamentalMonoid_iff {k : ℕ} (hk : 2 ≤ k) (a b c : ℤ) :
    u3 a b c ∈ fundamentalMonoid 3 k ↔
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∧
        ((a = 0 ∧ b = 0 ∧ c = 0) ∨ (k : ℤ) ≤ a ∨ (k : ℤ) ≤ b ∨ (k : ℤ) ≤ c) := by
  rw [mem_fundamentalMonoid_iff_of_two_le hk, u3_mem_unipotentNatMonoid_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← u3_one, u3_inj]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, j, hij, h⟩
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide)
            | (simp [entry_u3_01, entry_u3_02, entry_u3_12] at h; tauto)
  · rintro (h | h | h)
    · exact ⟨0, 1, by decide, by simpa [entry_u3_01] using h⟩
    · exact ⟨0, 2, by decide, by simpa [entry_u3_02] using h⟩
    · exact ⟨1, 2, by decide, by simpa [entry_u3_12] using h⟩

private theorem exists_nat_u3 {A : upperUnitriangularGroup (Fin 3) ℤ}
    (hA : A ∈ unipotentNatMonoid 3) : ∃ a b c : ℕ, A = u3 a b c := by
  have h := mem_unipotentNatMonoid.mp hA
  refine ⟨(entry A 0 1).toNat, (entry A 0 2).toNat, (entry A 1 2).toNat, ?_⟩
  conv_lhs => rw [eq_u3 A]
  simp [Int.toNat_of_nonneg (h 0 1), Int.toNat_of_nonneg (h 0 2), Int.toNat_of_nonneg (h 1 2)]

private noncomputable def p3 (a b : ℤ) : upperUnitriangularGroup (Fin 3) ℤ := u3 a b 0
private theorem p3_def (a b : ℤ) : p3 a b = u3 a b 0 := by rfl
private theorem entry_p3_01 (a b : ℤ) : entry (p3 a b) 0 1 = a := entry_u3_01 a b 0
private theorem entry_p3_02 (a b : ℤ) : entry (p3 a b) 0 2 = b := entry_u3_02 a b 0
private theorem p3_one : p3 0 0 = 1 := u3_one
private theorem p3_mul (a₁ b₁ a₂ b₂ : ℤ) : p3 a₁ b₁ * p3 a₂ b₂ = p3 (a₁ + a₂) (b₁ + b₂) := by
  simp [p3_def, u3_mul]
private theorem p3_inj (a₁ b₁ a₂ b₂ : ℤ) : p3 a₁ b₁ = p3 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  simp [p3_def, u3_inj]

private theorem p3_mem_parabolicSubgroup (a b : ℤ) : p3 a b ∈ parabolicSubgroup 3 := by
  rw [mem_parabolicSubgroup, p3_def]
  intro i j hi hij
  fin_cases i <;> fin_cases j <;> simp [entry_u3_12] at hi hij ⊢

private theorem p3_mem_natPoints_parabolic (a b : ℤ) :
    p3 a b ∈ natPoints (parabolicSubgroup 3) ↔ 0 ≤ a ∧ 0 ≤ b := by
  rw [mem_natPoints, p3_def, u3_mem_unipotentNatMonoid_iff]
  have hp := p3_mem_parabolicSubgroup a b; rw [p3_def] at hp
  exact ⟨fun h ↦ ⟨h.2.1, h.2.2.1⟩, fun h ↦ ⟨hp, h.1, h.2, le_rfl⟩⟩

private theorem exists_nat_p3 {A : upperUnitriangularGroup (Fin 3) ℤ}
    (hA : A ∈ natPoints (parabolicSubgroup 3)) : ∃ a b : ℕ, A = p3 a b := by
  rcases mem_natPoints.mp hA with ⟨hAP, hAU⟩
  have h := mem_unipotentNatMonoid.mp hAU
  refine ⟨(entry A 0 1).toNat, (entry A 0 2).toNat, ?_⟩
  have hc : entry A 1 2 = 0 := mem_parabolicSubgroup.mp hAP 1 2 (by decide) (by decide)
  conv_lhs => rw [eq_u3 A, hc]
  simp [p3_def, Int.toNat_of_nonneg (h 0 1), Int.toNat_of_nonneg (h 0 2)]

private theorem twoSidedFrobenius_eq_singleton {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hIrr : IsIrreducible G S) {C : upperUnitriangularGroup (Fin n) ℤ}
    (hC : C ∈ twoSidedFrobenius G (S : Set _)) :
    twoSidedFrobenius G (S : Set _) = {C} := by
  have hC' := mem_twoSidedFrobenius.mp hC
  have hproper : S ≠ natPoints G := fun hEq ↦ hC'.2.1 (hEq ▸ hC'.1)
  rcases Set.ncard_eq_one.mp (twoSidedFrobenius_ncard_eq_one_of_isIrreducible hIrr hproper) with
    ⟨C₀, hC₀⟩
  exact (Set.mem_singleton_iff.mp (hC₀ ▸ hC)) ▸ hC₀

private def rectBoxList (ka kb kc : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range ka).flatMap fun a ↦
    (List.range kb).flatMap fun b ↦
      (List.range kc).map fun c ↦ (a, b, c)

private theorem mem_rectBoxList {ka kb kc : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ rectBoxList ka kb kc ↔ x.1 < ka ∧ x.2.1 < kb ∧ x.2.2 < kc := by
  simp only [rectBoxList, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨a, ha, b, hb, c, hc, h⟩ ↦ h ▸ ⟨ha, hb, hc⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨x.1, h1, x.2.1, h2, x.2.2, h3, rfl⟩⟩

private def inRectBoxBool (ka kb kc : ℕ) (L : List (ℕ × ℕ × ℕ)) (a b c : ℕ) : Bool :=
  decide (ka ≤ a ∨ kb ≤ b ∨ kc ≤ c) || decide ((a, b, c) ∈ L)

private def submonoidOfRectBox (ka kb kc : ℕ) (L : List (ℕ × ℕ × ℕ)) (h0 : (0, 0, 0) ∈ L)
    (hmul : L.all (fun x ↦ L.all (fun y ↦
      inRectBoxBool ka kb kc L (x.1 + y.1) (x.2.1 + y.2.1 + x.1 * y.2.2) (x.2.2 + y.2.2))) =
      true) :
    Submonoid (upperUnitriangularGroup (Fin 3) ℤ) where
  carrier := {A | A ∈ unipotentNatMonoid 3 ∧
    (ka ≤ (entry A 0 1).toNat ∨ kb ≤ (entry A 0 2).toNat ∨ kc ≤ (entry A 1 2).toNat ∨
      ((entry A 0 1).toNat, (entry A 0 2).toNat, (entry A 1 2).toNat) ∈ L)}
  one_mem' := ⟨one_mem _, Or.inr (Or.inr (Or.inr (by simpa using h0)))⟩
  mul_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨mul_mem hA hB, ?_⟩
    rcases exists_nat_u3 hA with ⟨a₁, b₁, c₁, rfl⟩
    rcases exists_nat_u3 hB with ⟨a₂, b₂, c₂, rfl⟩
    simp only [entry_u3_01, entry_u3_02, entry_u3_12, Int.toNat_natCast] at hA' hB'
    rw [u3_nat_mul]
    simp only [entry_u3_01, entry_u3_02, entry_u3_12, Int.toNat_natCast]
    rcases hA' with ha | hb | hc | h1
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · rcases hB' with ha | hb | hc | h2 <;>
        first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) |
          exact Or.inr (Or.inr (Or.inl (by omega))) |
          (have hres := List.all_eq_true.mp (List.all_eq_true.mp hmul _ h1) _ h2;
           simp only [inRectBoxBool, Bool.or_eq_true, decide_eq_true_eq] at hres; tauto)

private theorem u3_nat_mem_submonoidOfRectBox_iff {ka kb kc : ℕ} {L : List (ℕ × ℕ × ℕ)}
    {h0 hmul} (a b c : ℕ) :
    u3 a b c ∈ submonoidOfRectBox ka kb kc L h0 hmul ↔ inRectBoxBool ka kb kc L a b c = true := by
  change (u3 a b c ∈ unipotentNatMonoid 3 ∧ _) ↔ _
  rw [u3_mem_unipotentNatMonoid_iff]
  simp only [entry_u3_01, entry_u3_02, entry_u3_12, Int.toNat_natCast, inRectBoxBool,
    Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨fun h ↦ by rcases h.2 with h1 | h1 | h1 | h1 <;> tauto, fun h ↦ ⟨⟨Int.natCast_nonneg _,
    Int.natCast_nonneg _, Int.natCast_nonneg _⟩, by rcases h with (h1 | h1 | h1) | h1 <;> tauto⟩⟩

private theorem fundamentalMonoid_le_submonoidOfRectBox {ka kb kc : ℕ}
    {L : List (ℕ × ℕ × ℕ)} {h0 hmul} {k : ℕ} (hk : max ka (max kb kc) ≤ k) (hk2 : 2 ≤ k) :
    fundamentalMonoid 3 k ≤ submonoidOfRectBox ka kb kc L h0 hmul := by
  intro A hA
  rcases exists_nat_u3 (fundamentalMonoid_le_unipotentNatMonoid 3 k hA) with ⟨a, b, c, rfl⟩
  rw [u3_mem_fundamentalMonoid_iff hk2] at hA
  rw [u3_nat_mem_submonoidOfRectBox_iff, inRectBoxBool, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  rcases hA.2 with ⟨ha, hb, hc⟩ | h | h | h
  · right
    have h000 : a = 0 ∧ b = 0 ∧ c = 0 := ⟨by omega, by omega, by omega⟩
    rcases h000 with ⟨rfl, rfl, rfl⟩; exact h0
  · left; left; omega
  · left; right; left; omega
  · left; right; right; omega

private theorem isUnipotentNumericalMonoid_submonoidOfRectBox {ka kb kc : ℕ}
    {L : List (ℕ × ℕ × ℕ)} {h0 hmul} :
    IsUnipotentNumericalMonoid ⊤ (submonoidOfRectBox ka kb kc L h0 hmul) := by
  let S := submonoidOfRectBox ka kb kc L h0 hmul
  let k : ℕ := max ka (max kb kc) + 2
  have hfk : fundamentalMonoid 3 k ≤ S :=
    fundamentalMonoid_le_submonoidOfRectBox (by omega) (by omega)
  have hSnat : S ≤ natPoints ⊤ := fun A hA ↦ mem_natPoints.mpr ⟨Subgroup.mem_top _, hA.1⟩
  have hfin : ((natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ)) : Set _) \
      (S : Set (upperUnitriangularGroup (Fin 3) ℤ))).Finite := by
    rw [natPoints_top]
    exact (fundamentalMonoid_finite_compl 3 k).subset fun A ⟨hAU, hAS⟩ ↦
      ⟨hAU, fun hAf ↦ hAS (hfk hAf)⟩
  refine ⟨hSnat, hfin, fg_of_finite_gaps ?_ hSnat hfin⟩
  rw [natPoints_top]; exact fg_unipotentNatMonoid 3

private theorem mem_rightFrobenius_submonoidOfRectBox_iff {ka kb kc : ℕ}
    {L : List (ℕ × ℕ × ℕ)} {h0 hmul} {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ rightFrobenius ⊤ (submonoidOfRectBox ka kb kc L h0 hmul : Set _) ↔
      ∃ a b c : ℕ, a < ka ∧ b < kb ∧ c < kc ∧ A = u3 a b c ∧ (a, b, c) ∉ L ∧
        (rectBoxList ka kb kc).all (fun x ↦ decide (x = (0, 0, 0)) ||
          inRectBoxBool ka kb kc L (x.1 + a) (x.2.1 + b + x.1 * c) (x.2.2 + c)) = true := by
  rw [mem_rightFrobenius, natPoints_top, SetLike.mem_coe]
  constructor
  · rintro ⟨hAU, hnotS, hmulF⟩
    rcases exists_nat_u3 hAU with ⟨a, b, c, rfl⟩
    rw [u3_nat_mem_submonoidOfRectBox_iff, inRectBoxBool, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq] at hnotS
    push Not at hnotS
    refine ⟨a, b, c, hnotS.1.1, hnotS.1.2.1, hnotS.1.2.2, rfl, hnotS.2, ?_⟩
    rw [List.all_eq_true]; intro x _
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases hx0 : x = (0, 0, 0)
    · exact Or.inl hx0
    · right
      have hXstar : u3 x.1 x.2.1 x.2.2 ∈ starSet (unipotentNatMonoid 3 : Set _) := by
        refine mem_starSet.mpr ⟨(u3_mem_unipotentNatMonoid_iff _ _ _).mpr
          ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩, fun h1 ↦ ?_⟩
        rw [← u3_one, u3_inj] at h1; simp only [Int.natCast_eq_zero] at h1
        exact hx0 (Prod.ext h1.1 (Prod.ext h1.2.1 h1.2.2))
      simpa only [u3_nat_mul, SetLike.mem_coe, u3_nat_mem_submonoidOfRectBox_iff]
        using hmulF _ hXstar
  · rintro ⟨a, b, c, ha, hb, hc, rfl, hnotL, hall⟩
    refine ⟨(u3_mem_unipotentNatMonoid_iff _ _ _).mpr
      ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩, ?_, ?_⟩
    · rw [u3_nat_mem_submonoidOfRectBox_iff, inRectBoxBool, Bool.or_eq_true,
        decide_eq_true_eq, decide_eq_true_eq]
      rintro ((h | h | h) | h) <;> first | omega | exact hnotL h
    · intro X hX
      rcases mem_starSet.mp hX with ⟨hXN, hX1⟩
      rcases exists_nat_u3 hXN with ⟨x, y, z, rfl⟩
      by_cases hbig : ka ≤ x ∨ kb ≤ y ∨ kc ≤ z
      · simp only [u3_nat_mul, SetLike.mem_coe, u3_nat_mem_submonoidOfRectBox_iff,
          inRectBoxBool, Bool.or_eq_true, decide_eq_true_eq]
        left; rcases hbig with h | h | h <;>
          first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)) |
            exact Or.inr (Or.inr (by omega))
      · push Not at hbig
        have hres := List.all_eq_true.mp hall (x, y, z)
          (mem_rectBoxList.mpr ⟨hbig.1, hbig.2.1, hbig.2.2⟩)
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hres
        rcases hres with ⟨rfl, rfl, rfl⟩ | hok
        · exact absurd u3_one hX1
        · simpa only [u3_nat_mul, SetLike.mem_coe, u3_nat_mem_submonoidOfRectBox_iff] using hok

private theorem corner_mem_twoSidedFrobenius_submonoidOfRectBox {ka kb kc : ℕ}
    {L : List (ℕ × ℕ × ℕ)} {h0 hmul} (hka : 1 ≤ ka) (hkb : 1 ≤ kb) (hkc : 1 ≤ kc)
    (hnot : (ka - 1, kb - 1, kc - 1) ∉ L) :
    u3 (ka - 1 : ℕ) (kb - 1 : ℕ) (kc - 1 : ℕ) ∈
      twoSidedFrobenius ⊤ (submonoidOfRectBox ka kb kc L h0 hmul : Set _) := by
  refine mem_twoSidedFrobenius.mpr ⟨mem_natPoints.mpr ⟨Subgroup.mem_top _,
    (u3_mem_unipotentNatMonoid_iff _ _ _).mpr (by omega)⟩, fun hmem ↦ ?_,
    fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · have h' : u3 (ka - 1 : ℕ) (kb - 1 : ℕ) (kc - 1 : ℕ) ∈ submonoidOfRectBox ka kb kc L h0 hmul :=
      by simpa using hmem
    rw [u3_nat_mem_submonoidOfRectBox_iff, inRectBoxBool, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq] at h'
    rcases h' with (h | h | h) | h <;> first | omega | exact hnot h
  · rcases mem_starSet.mp hX with ⟨hXN, hX1⟩
    rcases exists_nat_u3 (mem_natPoints.mp hXN).2 with ⟨x, y, z, rfl⟩
    rw [← u3_one, ne_eq, u3_inj] at hX1
    change u3 (ka - 1 : ℕ) (kb - 1 : ℕ) (kc - 1 : ℕ) * u3 x y z ∈
      submonoidOfRectBox ka kb kc L h0 hmul
    rw [u3_nat_mul, u3_nat_mem_submonoidOfRectBox_iff, inRectBoxBool, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    left; omega
  · rcases mem_starSet.mp hX with ⟨hXN, hX1⟩
    rcases exists_nat_u3 (mem_natPoints.mp hXN).2 with ⟨x, y, z, rfl⟩
    rw [← u3_one, ne_eq, u3_inj] at hX1
    change u3 x y z * u3 (ka - 1 : ℕ) (kb - 1 : ℕ) (kc - 1 : ℕ) ∈
      submonoidOfRectBox ka kb kc L h0 hmul
    rw [u3_nat_mul, u3_nat_mem_submonoidOfRectBox_iff, inRectBoxBool, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    left; omega

private theorem isIrreducible_of_gap_closure {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : IsUnipotentNumericalMonoid G S) {C : upperUnitriangularGroup (Fin n) ℤ}
    (hCF : C ∈ twoSidedFrobenius G (S : Set _))
    (hgap : ∀ A ∈ gaps G S, C ∈ Submonoid.closure ((S : Set _) ∪ {A})) :
    IsIrreducible G S := by
  refine (isIrreducible_def G S).mpr ⟨hS, fun T₁ T₂ hT₁ hT₂ hST₁ hST₂ hinf ↦ ?_⟩
  have hmem : ∀ T : Submonoid (upperUnitriangularGroup (Fin n) ℤ),
      S < T → T ≤ natPoints G → C ∈ T := by
    intro T hST hTN
    have hex : ∃ A ∈ T, A ∉ S := by
      by_contra hall; push Not at hall; exact hST.ne' (le_antisymm hall hST.le)
    rcases hex with ⟨A, hAT, hAnot⟩
    exact (Submonoid.closure_le.mpr (Set.union_subset hST.le
      (Set.singleton_subset_iff.mpr hAT))) (hgap A (mem_gaps.mpr ⟨hTN hAT, hAnot⟩))
  have h12 : C ∈ T₁ ⊓ T₂ := ⟨hmem T₁ hST₁ hT₁.le_natPoints, hmem T₂ hST₂ hT₂.le_natPoints⟩
  rw [hinf] at h12
  exact (mem_twoSidedFrobenius.mp hCF).2.1 h12

private theorem not_sq_entry01_eq_one {b c : ℤ} {S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ)}
    (hF : twoSidedFrobenius ⊤ (S : Set _) = {u3 1 b c})
    (h : ∃ B ∈ gaps ⊤ S, B * B ∈ twoSidedFrobenius ⊤ (S : Set _)) : False := by
  rcases h with ⟨B, _, hBB⟩
  rw [hF, Set.mem_singleton_iff] at hBB
  have h01 := congrArg (fun M ↦ entry M 0 1) hBB
  rw [entry_mul_upper B B (by decide)] at h01
  have hIoo : Finset.Ioo (0 : Fin 3) 1 = ∅ := by decide
  rw [hIoo, Finset.sum_empty, entry_u3_01] at h01
  omega

/-! ### 1. Disproof of Theorem `intro:T7'` -/

private def listN1 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1)]

private noncomputable def subtle1 : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) :=
  submonoidOfRectBox 2 2 2 listN1 (by decide) (by decide)

private theorem u3_nat_mem_subtle1_iff (a b c : ℕ) :
    u3 a b c ∈ subtle1 ↔ 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c ∨ (a, b, c) ∈ listN1 := by
  rw [subtle1, u3_nat_mem_submonoidOfRectBox_iff, inRectBoxBool]
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]

private theorem gaps_subtle1 :
    gaps ⊤ subtle1 = {u3 0 0 1, u3 0 1 0, u3 1 0 0, u3 1 1 1} := by
  ext A
  rw [mem_gaps, natPoints_top]
  constructor
  · rintro ⟨hAU, hnotS⟩
    rcases exists_nat_u3 hAU with ⟨a, b, c, rfl⟩
    rw [u3_nat_mem_subtle1_iff] at hnotS; push Not at hnotS
    have ha : a < 2 := hnotS.1; have hb : b < 2 := hnotS.2.1; have hc : c < 2 := hnotS.2.2.1
    have hnotL := hnotS.2.2.2
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first | exact absurd (by decide) hnotL | simp [u3_inj]
  · rintro (rfl | rfl | rfl | rfl) <;>
      refine ⟨(u3_mem_unipotentNatMonoid_iff _ _ _).mpr (by omega), fun h ↦ ?_⟩
    · have h' : u3 (0 : ℕ) (0 : ℕ) (1 : ℕ) ∈ subtle1 := by simpa using h
      rw [u3_nat_mem_subtle1_iff] at h'; revert h'; decide
    · have h' : u3 (0 : ℕ) (1 : ℕ) (0 : ℕ) ∈ subtle1 := by simpa using h
      rw [u3_nat_mem_subtle1_iff] at h'; revert h'; decide
    · have h' : u3 (1 : ℕ) (0 : ℕ) (0 : ℕ) ∈ subtle1 := by simpa using h
      rw [u3_nat_mem_subtle1_iff] at h'; revert h'; decide
    · have h' : u3 (1 : ℕ) (1 : ℕ) (1 : ℕ) ∈ subtle1 := by simpa using h
      rw [u3_nat_mem_subtle1_iff] at h'; revert h'; decide

private theorem u3_111_mem_twoSidedFrobenius_subtle1 :
    u3 1 1 1 ∈ twoSidedFrobenius ⊤ (subtle1 : Set _) := by
  change u3 (2 - 1 : ℕ) (2 - 1 : ℕ) (2 - 1 : ℕ) ∈
    twoSidedFrobenius ⊤ (submonoidOfRectBox 2 2 2 listN1 (by decide) (by decide) : Set _)
  exact corner_mem_twoSidedFrobenius_submonoidOfRectBox
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) (by decide : 1 ≤ 2) (by decide)

private theorem isIrreducible_subtle1 : IsIrreducible ⊤ subtle1 := by
  refine isIrreducible_of_gap_closure isUnipotentNumericalMonoid_submonoidOfRectBox
    u3_111_mem_twoSidedFrobenius_subtle1 fun A hA ↦ ?_
  have hS : ∀ x y z : ℕ, (x, y, z) ∈ listN1 →
      u3 x y z ∈ Submonoid.closure ((subtle1 : Set _) ∪ {A}) := fun x y z hx ↦
    Submonoid.subset_closure
      (Or.inl ((u3_nat_mem_subtle1_iff x y z).mpr (Or.inr (Or.inr (Or.inr hx)))))
  have hAcl : A ∈ Submonoid.closure ((subtle1 : Set _) ∪ {A}) :=
    Submonoid.subset_closure (Or.inr rfl)
  rw [gaps_subtle1] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · convert mul_mem hAcl (hS 1 1 0 (by decide)) using 1; simp [u3_mul]
  · convert mul_mem hAcl (hS 1 0 1 (by decide)) using 1; simp [u3_mul]
  · convert mul_mem (hS 0 1 1 (by decide)) hAcl using 1; simp [u3_mul]
  · exact hAcl

private theorem twoSidedFrobenius_subtle1 :
    twoSidedFrobenius ⊤ (subtle1 : Set _) = {u3 1 1 1} :=
  twoSidedFrobenius_eq_singleton isIrreducible_subtle1 u3_111_mem_twoSidedFrobenius_subtle1

private theorem isSymmetric_subtle1 : IsSymmetric ⊤ subtle1 := by
  refine (isSymmetric_def _ _).mpr ⟨isIrreducible_subtle1, fun A hA ↦ ?_⟩
  rw [gaps_subtle1] at hA; rw [twoSidedFrobenius_subtle1]
  rcases hA with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨u3 1 1 1, rfl, u3 0 0 1, rfl, u3 1 1 0,
      (u3_nat_mem_subtle1_iff 1 1 0).mpr (by decide), by simp [u3_mul]⟩
  · exact Or.inl ⟨u3 1 1 1, rfl, u3 0 1 0, rfl, u3 1 0 1,
      (u3_nat_mem_subtle1_iff 1 0 1).mpr (by decide), by simp [u3_mul]⟩
  · exact Or.inr ⟨u3 1 1 1, rfl, u3 0 1 1,
      (u3_nat_mem_subtle1_iff 0 1 1).mpr (by decide), u3 1 0 0, rfl, by simp [u3_mul]⟩
  · exact Or.inl ⟨u3 1 1 1, rfl, u3 1 1 1, rfl, 1, subtle1.one_mem, mul_one _⟩

private theorem not_isStronglySymmetric_subtle1 : ¬ IsStronglySymmetric ⊤ subtle1 := by
  intro hSSym; rw [isStronglySymmetric_def] at hSSym
  have h100 : u3 1 0 0 ∈ gaps ⊤ subtle1 := by rw [gaps_subtle1]; simp
  rcases hSSym.2 (u3 1 0 0) h100 with ⟨C, ⟨hCF, hCl⟩, _⟩
  rw [twoSidedFrobenius_subtle1, Set.mem_singleton_iff] at hCF; subst hCF
  rcases Set.mem_mul.mp hCl with ⟨A, hA, X, hXS, hEq⟩
  rw [Set.mem_singleton_iff] at hA; subst hA
  have hXU : X ∈ unipotentNatMonoid 3 :=
    (mem_natPoints.mp (isUnipotentNumericalMonoid_submonoidOfRectBox.le_natPoints hXS)).2
  rcases exists_nat_u3 hXU with ⟨a, b, c, rfl⟩
  rw [u3_mul, u3_inj] at hEq
  have ha : a = 0 := by omega
  have hc : c = 1 := by omega
  have hb : b = 0 := by omega
  subst ha hb hc
  have hmem : u3 (0 : ℕ) (0 : ℕ) (1 : ℕ) ∈ subtle1 := by simpa using hXS
  rw [u3_nat_mem_subtle1_iff] at hmem; revert hmem; decide

private theorem not_isStronglyPseudoSymmetric_subtle1 :
    ¬ IsStronglyPseudoSymmetric ⊤ subtle1 := by
  rw [isStronglyPseudoSymmetric_def]
  rintro ⟨_, B, hBg, hBB, _⟩
  exact not_sq_entry01_eq_one twoSidedFrobenius_subtle1 ⟨B, hBg, hBB⟩

/-- Refutes Theorem `intro:T7'`: the irreducible symmetric monoid `S_subtle1` in `U(3, ℕ)` is
neither strongly symmetric nor strongly pseudo-symmetric. -/
theorem disproof_theorem_intro_T7_prime :
    ¬ (∀ (n : ℕ) (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
      (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)),
      IsIrreducible G S → IsStronglySymmetric G S ∨ IsStronglyPseudoSymmetric G S) := by
  intro hall
  rcases hall 3 ⊤ subtle1 isIrreducible_subtle1 with h1 | h2
  · exact not_isStronglySymmetric_subtle1 h1
  · exact not_isStronglyPseudoSymmetric_subtle1 h2

/-! ### 2. Disproof of Theorem `intro:T7` -/

private def listT7 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 2, 2), (1, 0, 0),
   (1, 0, 1), (1, 0, 2), (1, 1, 1), (1, 1, 2), (1, 2, 2)]

private noncomputable def ceT7 : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) :=
  submonoidOfRectBox 2 4 3 listT7 (by decide) (by decide)

private theorem u3_nat_mem_ceT7_iff (a b c : ℕ) :
    u3 a b c ∈ ceT7 ↔ 2 ≤ a ∨ 4 ≤ b ∨ 3 ≤ c ∨ (a, b, c) ∈ listT7 := by
  rw [ceT7, u3_nat_mem_submonoidOfRectBox_iff, inRectBoxBool]
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]

private theorem u3_132_mem_twoSidedFrobenius_ceT7 :
    u3 1 3 2 ∈ twoSidedFrobenius ⊤ (ceT7 : Set _) := by
  change u3 (2 - 1 : ℕ) (4 - 1 : ℕ) (3 - 1 : ℕ) ∈
    twoSidedFrobenius ⊤ (submonoidOfRectBox 2 4 3 listT7 (by decide) (by decide) : Set _)
  exact corner_mem_twoSidedFrobenius_submonoidOfRectBox
    (by decide : 1 ≤ 2) (by decide : 1 ≤ 4) (by decide : 1 ≤ 3) (by decide)

private theorem ceT7_closure_gap {A : upperUnitriangularGroup (Fin 3) ℤ}
    (hA : A ∈ gaps ⊤ ceT7) :
    u3 1 3 2 ∈ Submonoid.closure ((ceT7 : Set _) ∪ {A}) := by
  rcases mem_gaps.mp hA with ⟨hAN, hnotS⟩
  rcases exists_nat_u3 (mem_natPoints.mp hAN).2 with ⟨a, b, c, rfl⟩
  rw [u3_nat_mem_ceT7_iff] at hnotS
  push Not at hnotS
  have hlist : (a, b, c) ∈
      ([(0, 1, 0), (0, 2, 0), (0, 3, 0), (0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 1, 2),
        (0, 3, 2), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 2, 1), (1, 3, 1), (1, 3, 2)] :
        List (ℕ × ℕ × ℕ)) := by
    have hbox : (rectBoxList 2 4 3).all (fun p ↦
        decide (p ∈ listT7) ||
        decide (p ∈ [(0, 1, 0), (0, 2, 0), (0, 3, 0), (0, 1, 1), (0, 2, 1), (0, 3, 1),
          (0, 1, 2), (0, 3, 2), (1, 1, 0), (1, 2, 0), (1, 3, 0), (1, 2, 1), (1, 3, 1),
          (1, 3, 2)])) = true := by decide
    have hres := List.all_eq_true.mp hbox (a, b, c)
      (mem_rectBoxList.mpr ⟨hnotS.1, hnotS.2.1, hnotS.2.2.1⟩)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hres
    exact hres.resolve_left hnotS.2.2.2
  have hs : ∀ x y z : ℕ, (x, y, z) ∈ listT7 →
      u3 x y z ∈ Submonoid.closure ((ceT7 : Set _) ∪ {u3 a b c}) := fun x y z hx ↦
    Submonoid.subset_closure (Or.inl ((u3_nat_mem_ceT7_iff x y z).mpr
      (Or.inr (Or.inr (Or.inr hx)))))
  have hA_cl : u3 a b c ∈ Submonoid.closure ((ceT7 : Set _) ∪ {u3 a b c}) :=
    Submonoid.subset_closure (Or.inr rfl)
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hlist
  rcases hlist with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · convert mul_mem hA_cl (hs 1 2 2 (by decide)) using 1; simp [u3_mul]
  · convert mul_mem hA_cl (hs 1 1 2 (by decide)) using 1; simp [u3_mul]
  · convert mul_mem hA_cl (hs 1 0 2 (by decide)) using 1; simp [u3_mul]
  · convert mul_mem (hs 1 1 1 (by decide)) hA_cl using 1; simp [u3_mul]
  · convert mul_mem (hs 1 0 1 (by decide)) hA_cl using 1; simp [u3_mul]
  · convert mul_mem hA_cl (hs 1 0 1 (by decide)) using 1; simp [u3_mul]
  · convert mul_mem (hs 1 0 0 (by decide)) hA_cl using 1; simp [u3_mul]
  · convert mul_mem hA_cl (hs 1 0 0 (by decide)) using 1; simp [u3_mul]
  · convert mul_mem hA_cl (hs 0 0 2 (by decide)) using 1; simp [u3_mul]
  · convert mul_mem (mul_mem (hs 0 0 1 (by decide)) hA_cl) (hs 0 0 1 (by decide)) using 1
    simp [u3_mul]
  · convert mul_mem (hs 0 0 2 (by decide)) hA_cl using 1; simp [u3_mul]
  · convert mul_mem hA_cl (hs 0 0 1 (by decide)) using 1; simp [u3_mul]
  · convert mul_mem (hs 0 0 1 (by decide)) hA_cl using 1; simp [u3_mul]
  · exact hA_cl

private theorem isIrreducible_ceT7 : IsIrreducible ⊤ ceT7 :=
  isIrreducible_of_gap_closure isUnipotentNumericalMonoid_submonoidOfRectBox
    u3_132_mem_twoSidedFrobenius_ceT7 fun _ hA ↦ ceT7_closure_gap hA

private theorem twoSidedFrobenius_ceT7 :
    twoSidedFrobenius ⊤ (ceT7 : Set _) = {u3 1 3 2} :=
  twoSidedFrobenius_eq_singleton isIrreducible_ceT7 u3_132_mem_twoSidedFrobenius_ceT7

private theorem not_isPseudoSymmetric_ceT7 : ¬ IsPseudoSymmetric ⊤ ceT7 := by
  rw [isPseudoSymmetric_def]
  rintro ⟨_, B, hBg, hBB, _⟩
  exact not_sq_entry01_eq_one twoSidedFrobenius_ceT7 ⟨B, hBg, hBB⟩

private theorem not_isSymmetric_ceT7 : ¬ IsSymmetric ⊤ ceT7 := by
  intro hSym; rw [isSymmetric_def] at hSym
  have h120 : u3 1 2 0 ∈ gaps ⊤ ceT7 := by
    refine mem_gaps.mpr ⟨mem_natPoints.mpr ⟨Subgroup.mem_top _,
      (u3_mem_unipotentNatMonoid_iff _ _ _).mpr (by omega)⟩, fun hmem ↦ ?_⟩
    have h' : u3 (1 : ℕ) (2 : ℕ) (0 : ℕ) ∈ ceT7 := by simpa using hmem
    rw [u3_nat_mem_ceT7_iff] at h'; revert h'; decide
  rcases hSym.2 (u3 1 2 0) h120 with ⟨C, hCF, hCmul⟩ | ⟨C, hCF, hCmul⟩
  · rw [twoSidedFrobenius_ceT7, Set.mem_singleton_iff] at hCF; subst hCF
    rcases Set.mem_mul.mp hCmul with ⟨A, hA, X, hXS, hEq⟩
    rw [Set.mem_singleton_iff] at hA; subst hA
    have hXU : X ∈ unipotentNatMonoid 3 :=
      (mem_natPoints.mp (isUnipotentNumericalMonoid_submonoidOfRectBox.le_natPoints hXS)).2
    rcases exists_nat_u3 hXU with ⟨a, b, c, rfl⟩
    rw [u3_mul, u3_inj] at hEq; omega
  · rw [twoSidedFrobenius_ceT7, Set.mem_singleton_iff] at hCF; subst hCF
    rcases Set.mem_mul.mp hCmul with ⟨X, hXS, A, hA, hEq⟩
    rw [Set.mem_singleton_iff] at hA; subst hA
    have hXU : X ∈ unipotentNatMonoid 3 :=
      (mem_natPoints.mp (isUnipotentNumericalMonoid_submonoidOfRectBox.le_natPoints hXS)).2
    rcases exists_nat_u3 hXU with ⟨a, b, c, rfl⟩
    rw [u3_mul, u3_inj] at hEq
    have ha : a = 0 := by omega
    have hb : b = 1 := by omega
    have hc : c = 2 := by omega
    subst ha hb hc
    have hmem : u3 (0 : ℕ) (1 : ℕ) (2 : ℕ) ∈ ceT7 := by simpa using hXS
    rw [u3_nat_mem_ceT7_iff] at hmem; revert hmem; decide

/-- Refutes Theorem `intro:T7`: there exists an irreducible unipotent numerical monoid in
`U(3, ℕ)` that is neither symmetric nor pseudo-symmetric. -/
theorem disproof_theorem_intro_T7 :
    ¬ (∀ (n : ℕ) (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
      (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)),
      IsIrreducible G S → IsSymmetric G S ∨ IsPseudoSymmetric G S) := by
  intro hall
  rcases hall 3 ⊤ ceT7 isIrreducible_ceT7 with h1 | h2
  · exact not_isSymmetric_ceT7 h1
  · exact not_isPseudoSymmetric_ceT7 h2

/-! ### 3. Disproof of Proposition `vol(Cube(C)) = 2 g(S)` -/

private noncomputable def ceCube2 : Submonoid (upperUnitriangularGroup (Fin 2) ℤ) where
  carrier := {A ∈ natPoints (parabolicSubgroup 2) | A = 1 ∨ 2 ≤ entry A 0 1}
  one_mem' := ⟨(natPoints (parabolicSubgroup 2)).one_mem, Or.inl rfl⟩
  mul_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨mul_mem hA hB, ?_⟩
    rcases hA' with rfl | hA2
    · simpa only [one_mul] using hB'
    · rcases hB' with rfl | hB2
      · simpa only [mul_one] using Or.inr hA2
      · right; rw [entry_mul_fin2]; omega

private theorem mem_ceCube2 {A : upperUnitriangularGroup (Fin 2) ℤ} :
    A ∈ ceCube2 ↔ A ∈ natPoints (parabolicSubgroup 2) ∧ (A = 1 ∨ 2 ≤ entry A 0 1) :=
  Iff.rfl

private theorem gaps_ceCube2 :
    gaps (parabolicSubgroup 2) ceCube2 = {elemMatrix (0 : Fin 2) 1 (by decide)} := by
  ext A
  rw [mem_gaps, mem_ceCube2, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hAN, hnot⟩
    have hnn := mem_unipotentNatMonoid_fin2.mp (mem_natPoints.mp hAN).2
    have hnot' : ¬ (A = 1 ∨ 2 ≤ entry A 0 1) := fun h ↦ hnot ⟨hAN, h⟩
    push Not at hnot'
    have hne0 : entry A 0 1 ≠ 0 := fun h0 ↦ hnot'.1 (eq_one_iff_fin2.mpr h0)
    have h1 : entry A 0 1 = 1 := by omega
    exact ext_entry_fin2 (by rw [h1, entry_elemMatrix]; norm_num)
  · rintro rfl
    refine ⟨mem_natPoints.mpr ⟨fin2_mem_parabolic _, elemMatrix_mem_unipotentNatMonoid _ _ _⟩,
      fun ⟨_, h⟩ ↦ ?_⟩
    rcases h with h1 | h2
    · exact elemMatrix_ne_one _ _ _ h1
    · rw [entry_elemMatrix] at h2; norm_num at h2

private theorem isUnipotentNumericalMonoid_ceCube2 :
    IsUnipotentNumericalMonoid (parabolicSubgroup 2) ceCube2 := by
  have hSle : ceCube2 ≤ natPoints (parabolicSubgroup 2) := fun _ h ↦ h.1
  have hfin : ((natPoints (parabolicSubgroup 2) : Set _) \
      (ceCube2 : Set (upperUnitriangularGroup (Fin 2) ℤ))).Finite := by
    have hEq : (natPoints (parabolicSubgroup 2) : Set _) \
        (ceCube2 : Set (upperUnitriangularGroup (Fin 2) ℤ)) =
        gaps (parabolicSubgroup 2) ceCube2 := by ext A; exact mem_gaps.symm
    rw [hEq, gaps_ceCube2]
    exact Set.finite_singleton _
  exact ⟨hSle, hfin, fg_of_finite_gaps (fg_natPoints_parabolicSubgroup 2) hSle hfin⟩

private theorem twoSidedFrobenius_ceCube2 :
    twoSidedFrobenius (parabolicSubgroup 2) (ceCube2 : Set _) =
      {elemMatrix (0 : Fin 2) 1 (by decide)} := by
  refine Set.Subset.antisymm ((twoSidedFrobenius_subset_gaps _ _).trans gaps_ceCube2.le) ?_
  rintro _ rfl
  have hE : elemMatrix (0 : Fin 2) 1 (by decide) ∈ natPoints (parabolicSubgroup 2) :=
    mem_natPoints.mpr ⟨fin2_mem_parabolic _, elemMatrix_mem_unipotentNatMonoid _ _ _⟩
  have hmul : ∀ X ∈ starSet (natPoints (parabolicSubgroup 2) : Set _),
      elemMatrix (0 : Fin 2) 1 (by decide) * X ∈ ceCube2 := by
    intro X hX
    rcases mem_starSet.mp hX with ⟨hXN, hX1⟩
    have hXnn := mem_unipotentNatMonoid_fin2.mp (mem_natPoints.mp hXN).2
    have hXpos : 1 ≤ entry X 0 1 := by
      have hne : entry X 0 1 ≠ 0 := fun h0 ↦ hX1 (eq_one_iff_fin2.mpr h0)
      omega
    refine mem_ceCube2.mpr ⟨mul_mem hE hXN, Or.inr ?_⟩
    rw [entry_mul_fin2, entry_elemMatrix]; norm_num; omega
  refine mem_twoSidedFrobenius.mpr ⟨hE, fun h ↦ ?_, hmul, fun X hX ↦ ?_⟩
  · have h' : elemMatrix (0 : Fin 2) 1 (by decide) ∈ gaps (parabolicSubgroup 2) ceCube2 := by
      rw [gaps_ceCube2]; rfl
    exact (mem_gaps.mp h').2 h
  · have hcomm : X * elemMatrix (0 : Fin 2) 1 (by decide) =
        elemMatrix (0 : Fin 2) 1 (by decide) * X :=
      ext_entry_fin2 (by rw [entry_mul_fin2, entry_mul_fin2, add_comm])
    rw [hcomm]; exact hmul X hX

private theorem isStronglySymmetric_ceCube2 :
    IsStronglySymmetric (parabolicSubgroup 2) ceCube2 := by
  have hIrr : IsIrreducible (parabolicSubgroup 2) ceCube2 := by
    refine isIrreducible_of_twoSidedFrobenius_card_one isUnipotentNumericalMonoid_ceCube2
      (by rw [twoSidedFrobenius_ceCube2, Set.ncard_singleton]) fun A hA ↦ ?_
    rw [gaps_ceCube2, Set.mem_singleton_iff] at hA; subst hA
    refine Or.inl ⟨elemMatrix (0 : Fin 2) 1 (by decide), ?_,
      elemMatrix (0 : Fin 2) 1 (by decide), rfl, 1, ceCube2.one_mem, mul_one _⟩
    rw [twoSidedFrobenius_ceCube2]; rfl
  refine (isStronglySymmetric_def _ _).mpr ⟨hIrr, fun A hA ↦ ?_⟩
  rw [gaps_ceCube2, Set.mem_singleton_iff] at hA; subst hA
  refine ⟨elemMatrix (0 : Fin 2) 1 (by decide), ⟨?_,
    ⟨elemMatrix (0 : Fin 2) 1 (by decide), rfl, 1, ceCube2.one_mem, mul_one _⟩⟩,
    ⟨1, ceCube2.one_mem, elemMatrix (0 : Fin 2) 1 (by decide), rfl, one_mul _⟩⟩
  rw [twoSidedFrobenius_ceCube2]; rfl

private theorem p3_nat_mul (a₁ b₁ a₂ b₂ : ℕ) :
    p3 a₁ b₁ * p3 a₂ b₂ = p3 ((a₁ + a₂ : ℕ) : ℤ) ((b₁ + b₂ : ℕ) : ℤ) := by
  rw [p3_mul]; push_cast; rfl

private def listG_FS2 : List (ℕ × ℕ) :=
  [(1, 0), (1, 1), (1, 2), (1, 3), (3, 0), (3, 1), (3, 2), (3, 3)]

private theorem not_mem_listG_FS2_imp {a b : ℕ} (h : (a, b) ∉ listG_FS2) (ha : a = 1 ∨ a = 3) :
    4 ≤ b := by
  by_contra hlt; have hb : b < 4 := by omega
  rcases ha with rfl | rfl <;> interval_cases b <;> exact h (by decide)

private noncomputable def ceCube3 : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) where
  carrier := {A ∈ natPoints (parabolicSubgroup 3) |
    ((entry A 0 1).toNat, (entry A 0 2).toNat) ∉ listG_FS2}
  one_mem' := ⟨(natPoints (parabolicSubgroup 3)).one_mem, by
    simp only [entry_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, Int.toNat_zero]; decide⟩
  mul_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨mul_mem hA hB, ?_⟩
    rcases exists_nat_p3 hA with ⟨a₁, b₁, rfl⟩
    rcases exists_nat_p3 hB with ⟨a₂, b₂, rfl⟩
    simp only [entry_p3_01, entry_p3_02, Int.toNat_natCast] at hA' hB'
    rw [p3_nat_mul, entry_p3_01, entry_p3_02, Int.toNat_natCast, Int.toNat_natCast]
    have ha1 := not_mem_listG_FS2_imp hA'; have ha2 := not_mem_listG_FS2_imp hB'
    intro hmem
    simp only [listG_FS2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private theorem mem_ceCube3 {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ ceCube3 ↔
      A ∈ natPoints (parabolicSubgroup 3) ∧
        ((entry A 0 1).toNat, (entry A 0 2).toNat) ∉ listG_FS2 :=
  Iff.rfl

private theorem gaps_ceCube3 :
    gaps (parabolicSubgroup 3) ceCube3 =
      (fun t : ℕ × ℕ ↦ p3 t.1 t.2) '' {t | t ∈ listG_FS2} := by
  ext A
  rw [mem_gaps, mem_ceCube3, Set.mem_image]
  constructor
  · rintro ⟨hAN, hnot⟩
    rcases exists_nat_p3 hAN with ⟨a, b, rfl⟩
    have hnot' : ¬ ((entry (p3 a b) 0 1).toNat, (entry (p3 a b) 0 2).toNat) ∉ listG_FS2 :=
      fun h ↦ hnot ⟨hAN, h⟩
    push Not at hnot'
    simp only [entry_p3_01, entry_p3_02, Int.toNat_natCast] at hnot'
    exact ⟨(a, b), hnot', rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(p3_mem_natPoints_parabolic _ _).mpr
      ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩, fun ⟨_, hnot⟩ ↦ ?_⟩
    simp only [entry_p3_01, entry_p3_02, Int.toNat_natCast] at hnot
    exact hnot ht

private theorem genus_ceCube3 : genus (parabolicSubgroup 3) ceCube3 = 8 := by
  have hinj : Function.Injective (fun t : ℕ × ℕ ↦ p3 t.1 t.2) := fun x y hEq ↦ by
    rw [p3_inj] at hEq; exact Prod.ext (by omega) (by omega)
  have hnodup : listG_FS2.Nodup := by decide
  have hset : {t : ℕ × ℕ | t ∈ listG_FS2} = (listG_FS2.toFinset : Set (ℕ × ℕ)) := by ext t; simp
  rw [genus_def, gaps_ceCube3, Set.ncard_image_of_injective _ hinj, hset,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]; decide

private theorem isUnipotentNumericalMonoid_ceCube3 :
    IsUnipotentNumericalMonoid (parabolicSubgroup 3) ceCube3 := by
  have hSle : ceCube3 ≤ natPoints (parabolicSubgroup 3) := fun _ h ↦ h.1
  have hfin : ((natPoints (parabolicSubgroup 3) : Set _) \
      (ceCube3 : Set (upperUnitriangularGroup (Fin 3) ℤ))).Finite := by
    have hEq : (natPoints (parabolicSubgroup 3) : Set _) \
        (ceCube3 : Set (upperUnitriangularGroup (Fin 3) ℤ)) =
        gaps (parabolicSubgroup 3) ceCube3 := by ext A; exact mem_gaps.symm
    rw [hEq, gaps_ceCube3]
    exact (List.finite_toSet listG_FS2).image _
  exact ⟨hSle, hfin, fg_of_finite_gaps (fg_natPoints_parabolicSubgroup 3) hSle hfin⟩

private theorem twoSidedFrobenius_ceCube3 :
    twoSidedFrobenius (parabolicSubgroup 3) (ceCube3 : Set _) = {p3 3 3} := by
  ext A
  constructor
  · intro hA
    have hAgap : A ∈ gaps (parabolicSubgroup 3) ceCube3 := twoSidedFrobenius_subset_gaps _ _ hA
    rw [gaps_ceCube3] at hAgap
    rcases hAgap with ⟨⟨a, b⟩, hab, rfl⟩
    have hL := (mem_twoSidedFrobenius.mp hA).2.2.1
    have hmem : ∀ x y : ℕ, 0 < x + y → (a + x, b + y) ∉ listG_FS2 := fun x y hpos ↦ by
      have hp : p3 x y ∈ starSet (natPoints (parabolicSubgroup 3) : Set _) := by
        rw [mem_starSet, SetLike.mem_coe, p3_mem_natPoints_parabolic, ← p3_one, ne_eq, p3_inj]
        omega
      have hbad := hL (p3 x y) hp
      rw [SetLike.mem_coe, p3_nat_mul, mem_ceCube3, entry_p3_01, entry_p3_02,
        Int.toNat_natCast, Int.toNat_natCast] at hbad
      exact hbad.2
    simp only [listG_FS2, List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
      | exact absurd (by decide : (1 + 2, _ + 0) ∈ listG_FS2) (hmem 2 0 (by omega))
      | exact absurd (by decide : (3 + 0, _ + 1) ∈ listG_FS2) (hmem 0 1 (by omega))
      | rfl
  · rintro rfl
    have h33 : ∀ X ∈ starSet (natPoints (parabolicSubgroup 3) : Set _),
        p3 3 3 * X ∈ ceCube3 := by
      intro X hX
      rcases mem_starSet.mp hX with ⟨hXN, hX1⟩
      rcases exists_nat_p3 hXN with ⟨x, y, rfl⟩
      rw [← p3_one, ne_eq, p3_inj] at hX1
      refine mem_ceCube3.mpr ⟨mul_mem ((p3_mem_natPoints_parabolic 3 3).mpr (by omega)) hXN, ?_⟩
      change ((entry (p3 (3 : ℕ) (3 : ℕ) * p3 x y) 0 1).toNat,
        (entry (p3 (3 : ℕ) (3 : ℕ) * p3 x y) 0 2).toNat) ∉ listG_FS2
      rw [p3_nat_mul, entry_p3_01, entry_p3_02, Int.toNat_natCast, Int.toNat_natCast]
      intro hmem
      simp only [listG_FS2, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with h | h | h | h | h | h | h | h <;> omega
    refine mem_twoSidedFrobenius.mpr ⟨(p3_mem_natPoints_parabolic 3 3).mpr (by omega),
      fun h ↦ ?_, h33, fun X hX ↦ ?_⟩
    · rw [SetLike.mem_coe, mem_ceCube3, entry_p3_01, entry_p3_02] at h; exact h.2 (by decide)
    · rcases mem_starSet.mp hX with ⟨hXN, _⟩
      rcases exists_nat_p3 hXN with ⟨x, y, rfl⟩
      have hcomm' : p3 x y * p3 3 3 = p3 3 3 * p3 x y := by rw [p3_mul, p3_mul]; ring_nf
      rw [hcomm']; exact h33 (p3 x y) hX

private theorem isStronglySymmetric_ceCube3 :
    IsStronglySymmetric (parabolicSubgroup 3) ceCube3 := by
  have hcomp : ∀ A ∈ gaps (parabolicSubgroup 3) ceCube3,
      ∃ B ∈ ceCube3, A * B = p3 3 3 ∧ B * A = p3 3 3 := by
    intro A hA
    rw [gaps_ceCube3] at hA
    rcases hA with ⟨⟨a, b⟩, hab, rfl⟩
    simp only [listG_FS2, List.mem_cons, List.not_mem_nil, or_false] at hab
    have hab_le : a ≤ 3 ∧ b ≤ 3 := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hB : p3 (3 - a : ℕ) (3 - b : ℕ) ∈ ceCube3 := by
      refine mem_ceCube3.mpr ⟨(p3_mem_natPoints_parabolic _ _).mpr (by omega), ?_⟩
      rw [entry_p3_01, entry_p3_02, Int.toNat_natCast, Int.toNat_natCast]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    refine ⟨p3 (3 - a : ℕ) (3 - b : ℕ), hB, ?_, ?_⟩ <;>
      · rw [p3_mul, p3_inj]; omega
  have hIrr : IsIrreducible (parabolicSubgroup 3) ceCube3 := by
    refine isIrreducible_of_twoSidedFrobenius_card_one isUnipotentNumericalMonoid_ceCube3
      (by rw [twoSidedFrobenius_ceCube3, Set.ncard_singleton]) fun A hA ↦ ?_
    rcases hcomp A hA with ⟨B, hBS, hAB, _⟩
    rw [twoSidedFrobenius_ceCube3]
    exact Or.inl ⟨p3 3 3, rfl, A, rfl, B, hBS, hAB⟩
  refine (isStronglySymmetric_def _ _).mpr ⟨hIrr, fun A hA ↦ ?_⟩
  rcases hcomp A hA with ⟨B, hBS, hAB, hBA⟩
  rw [twoSidedFrobenius_ceCube3]
  exact ⟨p3 3 3, ⟨rfl, A, rfl, B, hBS, hAB⟩, B, hBS, A, rfl, hBA⟩

/-- Refutes the second assertion `vol(Cube(C)) = 2 g(S)` of the final proposition in
`S:Irreducibility`: in `P(2, ℕ)` with `C = E_{0,1}` (`g = 1`, `vol = 1 ≠ 2`) and in `P(3, ℕ)`
with `S = F:S2`, `C = p3 3 3` (`g = 8`, `vol = 3 * 3 = 9 ≠ 16`), the Euclidean cube volume is
strictly smaller than `2 g(S)` (whereas the integer lattice-point count equals `2 g(S)`). -/
theorem disproof_prop_cube_volume :
    (¬ ∀ (n : ℕ), 2 ≤ n → ∀ (G : Subgroup (upperUnitriangularGroup (Fin n) ℤ))
        (S : Submonoid (upperUnitriangularGroup (Fin n) ℤ))
        (C : upperUnitriangularGroup (Fin n) ℤ),
        IsStronglySymmetric G S →
        G = parabolicSubgroup n →
        C ∈ twoSidedFrobenius G (S : Set _) →
        (∏ j : {j : Fin n // 0 < j.1},
          (entry C ⟨0, lt_trans j.2 j.1.2⟩ j.1).toNat) = 2 * genus G S) ∧
    (∃ (S : Submonoid (upperUnitriangularGroup (Fin 2) ℤ))
        (C : upperUnitriangularGroup (Fin 2) ℤ),
        IsStronglySymmetric (parabolicSubgroup 2) S ∧
        twoSidedFrobenius (parabolicSubgroup 2) (S : Set _) = {C} ∧
        genus (parabolicSubgroup 2) S = 1 ∧
        (∏ j : {j : Fin 2 // 0 < j.1},
          (entry C ⟨0, lt_trans j.2 j.1.2⟩ j.1).toNat) = 1 ∧
        (∏ j : {j : Fin 2 // 0 < j.1},
          (entry C ⟨0, lt_trans j.2 j.1.2⟩ j.1).toNat) ≠ 2 * genus (parabolicSubgroup 2) S) ∧
    (∃ (S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ))
        (C : upperUnitriangularGroup (Fin 3) ℤ),
        IsStronglySymmetric (parabolicSubgroup 3) S ∧
        twoSidedFrobenius (parabolicSubgroup 3) (S : Set _) = {C} ∧
        genus (parabolicSubgroup 3) S = 8 ∧
        (∏ j : {j : Fin 3 // 0 < j.1},
          (entry C ⟨0, lt_trans j.2 j.1.2⟩ j.1).toNat) = 9 ∧
        (∏ j : {j : Fin 3 // 0 < j.1},
          (entry C ⟨0, lt_trans j.2 j.1.2⟩ j.1).toNat) ≠
            2 * genus (parabolicSubgroup 3) S) := by
  have hg2 : genus (parabolicSubgroup 2) ceCube2 = 1 := by
    rw [genus_def, gaps_ceCube2, Set.ncard_singleton]
  have hprod2 : (∏ j : {j : Fin 2 // 0 < j.1},
      (entry (elemMatrix (0 : Fin 2) 1 (by decide)) ⟨0, lt_trans j.2 j.1.2⟩ j.1).toNat) = 1 := by
    have huniv : (Finset.univ : Finset {j : Fin 2 // 0 < j.1}) = {⟨1, by decide⟩} := by
      ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
    rw [huniv, Finset.prod_singleton, entry_elemMatrix]; norm_num
  have hprod3 : (∏ j : {j : Fin 3 // 0 < j.1},
      (entry (p3 3 3) ⟨0, lt_trans j.2 j.1.2⟩ j.1).toNat) = 9 := by
    have huniv : (Finset.univ : Finset {j : Fin 3 // 0 < j.1}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
    rw [huniv, Finset.prod_pair (by decide)]
    change (entry (p3 3 3) 0 1).toNat * (entry (p3 3 3) 0 2).toNat = 9
    rw [entry_p3_01, entry_p3_02]; norm_num
  refine ⟨fun hall ↦ ?_,
    ⟨ceCube2, elemMatrix (0 : Fin 2) 1 (by decide), isStronglySymmetric_ceCube2,
      twoSidedFrobenius_ceCube2, hg2, hprod2, by omega⟩,
    ⟨ceCube3, p3 3 3, isStronglySymmetric_ceCube3,
      twoSidedFrobenius_ceCube3, genus_ceCube3, hprod3, by omega⟩⟩
  have hbad := hall 2 (by decide) (parabolicSubgroup 2) ceCube2
    (elemMatrix (0 : Fin 2) 1 (by decide)) isStronglySymmetric_ceCube2 rfl
    (by rw [twoSidedFrobenius_ceCube2]; rfl)
  omega

/-! ### 4. Counterexamples to the Non-Commutative One-Sided Apéry Theorem -/

private theorem subtle1_ne_natPoints : subtle1 ≠ natPoints ⊤ := fun hEq ↦ by
  have h100 : u3 1 0 0 ∈ natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ)) :=
    mem_natPoints.mpr ⟨Subgroup.mem_top _, (u3_mem_unipotentNatMonoid_iff _ _ _).mpr (by omega)⟩
  rw [← hEq] at h100
  have h' : u3 (1 : ℕ) (0 : ℕ) (0 : ℕ) ∈ subtle1 := by simpa using h100
  rw [u3_nat_mem_subtle1_iff] at h'; revert h'; decide

/-- Counterexample to the left half of the unnumbered theorem following `T:PF_Apery` in
`U(3, ℕ)`: with `S = S_subtle1` and `A = u3 0 1 1 ∈ S*`, `u3 1 0 0 ∈ PF_l(S)` satisfies
`A * u3 1 0 0 = u3 1 1 1 ∉ S`, so `u3 1 0 0 ∉ A⁻¹ · maxLeft Ap_l(S, A)`. -/
theorem exists_counterexample_leftPseudoFrobenius_apery :
    ∃ (S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ))
      (A : upperUnitriangularGroup (Fin 3) ℤ),
      IsUnipotentNumericalMonoid ⊤ S ∧
      S ≠ natPoints ⊤ ∧
      A ∈ starSet (S : Set _) ∧
      leftPseudoFrobenius ⊤ S (S : Set _) ≠
        (fun B ↦ A⁻¹ * B) '' maxLeft S (leftApery S A) := by
  have hS : IsUnipotentNumericalMonoid ⊤ subtle1 := isUnipotentNumericalMonoid_submonoidOfRectBox
  have hA : u3 0 1 1 ∈ starSet (subtle1 : Set _) := by
    refine mem_starSet.mpr ⟨(u3_nat_mem_subtle1_iff 0 1 1).mpr (by decide), fun h1 ↦ ?_⟩
    rw [← u3_one, u3_inj] at h1; omega
  have hZpf : u3 1 0 0 ∈ leftPseudoFrobenius ⊤ subtle1 (subtle1 : Set _) := by
    refine mem_leftPseudoFrobenius.mpr ⟨mem_natPoints.mpr ⟨Subgroup.mem_top _,
      (u3_mem_unipotentNatMonoid_iff _ _ _).mpr (by omega)⟩, fun hmem ↦ ?_, fun X hX ↦ ?_⟩
    · have h' : u3 (1 : ℕ) (0 : ℕ) (0 : ℕ) ∈ subtle1 := by simpa using hmem
      rw [u3_nat_mem_subtle1_iff] at h'; revert h'; decide
    · rcases mem_starSet.mp hX with ⟨hXS, hX1⟩
      have hXU : X ∈ unipotentNatMonoid 3 := (mem_natPoints.mp (hS.le_natPoints hXS)).2
      rcases exists_nat_u3 hXU with ⟨x, y, z, rfl⟩
      rw [← u3_one, ne_eq, u3_inj] at hX1
      have hX' : u3 x y z ∈ subtle1 := by simpa using hXS
      rw [u3_nat_mem_subtle1_iff] at hX'
      change u3 (1 : ℕ) (0 : ℕ) (0 : ℕ) * u3 x y z ∈ subtle1
      rw [u3_nat_mul, u3_nat_mem_subtle1_iff]
      rcases hX' with hx | hy | hz | hin
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · simp only [listN1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hin
        rcases hin with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          first | exact absurd ⟨rfl, rfl, rfl⟩ hX1 | exact Or.inl (by omega) |
            exact Or.inr (Or.inl (by omega))
  have hZnot : u3 1 0 0 ∉
      (fun B ↦ (u3 0 1 1)⁻¹ * B) '' maxLeft subtle1 (leftApery subtle1 (u3 0 1 1)) := by
    rintro ⟨B, hB, hEq⟩
    have hBS : B ∈ subtle1 := (mem_leftApery.mp (mem_maxLeft.mp hB).1).1
    have hmul : u3 0 1 1 * u3 1 0 0 = B := by rw [← hEq]; group
    have h111 : u3 (1 : ℕ) (1 : ℕ) (1 : ℕ) ∈ subtle1 := by
      have : u3 0 1 1 * u3 1 0 0 = u3 1 1 1 := by simp [u3_mul]
      simpa [← this, hmul] using hBS
    rw [u3_nat_mem_subtle1_iff] at h111; revert h111; decide
  exact ⟨subtle1, u3 0 1 1, hS, subtle1_ne_natPoints, hA, fun hEq ↦ hZnot (hEq ▸ hZpf)⟩

/-- Counterexample to the right half of the unnumbered theorem following `T:PF_Apery` in
`U(3, ℕ)`: with `S = S_subtle1` and `A = u3 1 1 0 ∈ S*`, `u3 0 0 1 ∈ PF_r(S)` satisfies
`u3 0 0 1 * A = u3 1 1 1 ∉ S`, so `u3 0 0 1 ∉ maxRight Ap_r(S, A) · A⁻¹`. -/
theorem exists_counterexample_rightPseudoFrobenius_apery :
    ∃ (S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ))
      (A : upperUnitriangularGroup (Fin 3) ℤ),
      IsUnipotentNumericalMonoid ⊤ S ∧
      S ≠ natPoints ⊤ ∧
      A ∈ starSet (S : Set _) ∧
      rightPseudoFrobenius ⊤ S (S : Set _) ≠
        (fun B ↦ B * A⁻¹) '' maxRight S (rightApery S A) := by
  have hS : IsUnipotentNumericalMonoid ⊤ subtle1 := isUnipotentNumericalMonoid_submonoidOfRectBox
  have hA : u3 1 1 0 ∈ starSet (subtle1 : Set _) := by
    refine mem_starSet.mpr ⟨(u3_nat_mem_subtle1_iff 1 1 0).mpr (by decide), fun h1 ↦ ?_⟩
    rw [← u3_one, u3_inj] at h1; omega
  have hZpf : u3 0 0 1 ∈ rightPseudoFrobenius ⊤ subtle1 (subtle1 : Set _) := by
    refine mem_rightPseudoFrobenius.mpr ⟨mem_natPoints.mpr ⟨Subgroup.mem_top _,
      (u3_mem_unipotentNatMonoid_iff _ _ _).mpr (by omega)⟩, fun hmem ↦ ?_, fun X hX ↦ ?_⟩
    · have h' : u3 (0 : ℕ) (0 : ℕ) (1 : ℕ) ∈ subtle1 := by simpa using hmem
      rw [u3_nat_mem_subtle1_iff] at h'; revert h'; decide
    · rcases mem_starSet.mp hX with ⟨hXS, hX1⟩
      have hXU : X ∈ unipotentNatMonoid 3 := (mem_natPoints.mp (hS.le_natPoints hXS)).2
      rcases exists_nat_u3 hXU with ⟨x, y, z, rfl⟩
      rw [← u3_one, ne_eq, u3_inj] at hX1
      have hX' : u3 x y z ∈ subtle1 := by simpa using hXS
      rw [u3_nat_mem_subtle1_iff] at hX'
      change u3 x y z * u3 (0 : ℕ) (0 : ℕ) (1 : ℕ) ∈ subtle1
      rw [u3_nat_mul, u3_nat_mem_subtle1_iff]
      rcases hX' with hx | hy | hz | hin
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · simp only [listN1, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hin
        rcases hin with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          first | exact absurd ⟨rfl, rfl, rfl⟩ hX1 | exact Or.inr (Or.inl (by omega)) |
            exact Or.inr (Or.inr (Or.inl (by omega)))
  have hZnot : u3 0 0 1 ∉
      (fun B ↦ B * (u3 1 1 0)⁻¹) '' maxRight subtle1 (rightApery subtle1 (u3 1 1 0)) := by
    rintro ⟨B, hB, hEq⟩
    have hBS : B ∈ subtle1 := (mem_rightApery.mp (mem_maxRight.mp hB).1).1
    have hmul : u3 0 0 1 * u3 1 1 0 = B := by rw [← hEq]; group
    have h111 : u3 (1 : ℕ) (1 : ℕ) (1 : ℕ) ∈ subtle1 := by
      have : u3 0 0 1 * u3 1 1 0 = u3 1 1 1 := by simp [u3_mul]
      simpa [← this, hmul] using hBS
    rw [u3_nat_mem_subtle1_iff] at h111; revert h111; decide
  exact ⟨subtle1, u3 1 1 0, hS, subtle1_ne_natPoints, hA, fun hEq ↦ hZnot (hEq ▸ hZpf)⟩

/-! ### 5. Disproof of Example `E2:fundamental` -/

private theorem isUnipotentNumericalMonoid_fundamentalMonoid32 :
    IsUnipotentNumericalMonoid (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ))
      (fundamentalMonoid 3 2) := by
  have hSnat : fundamentalMonoid 3 2 ≤ natPoints ⊤ := fun A hA ↦
    mem_natPoints.mpr ⟨Subgroup.mem_top _, fundamentalMonoid_le_unipotentNatMonoid 3 2 hA⟩
  have hfin : ((natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ)) : Set _) \
      (fundamentalMonoid 3 2 : Set (upperUnitriangularGroup (Fin 3) ℤ))).Finite := by
    rw [natPoints_top]; exact fundamentalMonoid_finite_compl 3 2
  refine ⟨hSnat, hfin, fg_of_finite_gaps ?_ hSnat hfin⟩
  rw [natPoints_top]; exact fg_unipotentNatMonoid 3

/-- Refutes literal Example `E2:fundamental`: unpunctured `U(n, ℕ)_k` contains `1` and hence fails
to be an ideal of `S` whenever `U(n, ℕ)_k < S` (both for `S = U(3, ℕ), k = 2` and for the proper
monoid `S = U(3, ℕ)_2, k = 3`). -/
theorem disproof_example_E2_fundamental :
    IsUnipotentNumericalMonoid ⊤
        (natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ))) ∧
      generatingNumber ⊤
        (natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ))) ≤ 2 ∧
      ¬ (∀ A ∈ fundamentalMonoid 3 2,
          ∀ B ∈ natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ)),
          A * B ∈ fundamentalMonoid 3 2) ∧
      (∃ (S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ)) (k : ℕ),
        IsUnipotentNumericalMonoid ⊤ S ∧ S ≠ natPoints ⊤ ∧
          generatingNumber ⊤ S ≤ k ∧
          ¬ (∀ A ∈ fundamentalMonoid 3 k, ∀ B ∈ S, A * B ∈ fundamentalMonoid 3 k)) := by
  have hS0 : IsUnipotentNumericalMonoid ⊤
      (natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ))) :=
    ⟨le_rfl, by simp, by rw [natPoints_top]; exact fg_unipotentNatMonoid 3⟩
  have hr0 : generatingNumber ⊤
      (natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ))) ≤ 2 :=
    (generatingNumber_le_iff hS0 (by decide)).mpr fun A hA ↦
      mem_natPoints.mpr ⟨Subgroup.mem_top _, fundamentalMonoid_le_unipotentNatMonoid 3 2 hA.1⟩
  have hnot0 : ¬ (∀ A ∈ fundamentalMonoid 3 2,
      ∀ B ∈ natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ)),
      A * B ∈ fundamentalMonoid 3 2) := by
    intro h
    have hbad := h 1 (fundamentalMonoid 3 2).one_mem (elemMatrix (0 : Fin 3) 1 (by decide))
      (mem_natPoints.mpr ⟨Subgroup.mem_top _, elemMatrix_mem_unipotentNatMonoid _ _ _⟩)
    rw [one_mul, mem_fundamentalMonoid_iff_of_two_le (by decide)] at hbad
    rcases hbad.2 with h1 | ⟨i, j, hij, hle⟩
    · exact elemMatrix_ne_one _ _ _ h1
    · rw [entry_elemMatrix] at hle; split_ifs at hle <;> omega
  have hprop2 : fundamentalMonoid 3 2 ≠ natPoints ⊤ := fun hEq ↦ by
    have hmem : elemMatrix (0 : Fin 3) 1 (by decide) ∈
        natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ)) :=
      mem_natPoints.mpr ⟨Subgroup.mem_top _, elemMatrix_mem_unipotentNatMonoid _ _ _⟩
    rw [← hEq, mem_fundamentalMonoid_iff_of_two_le (by decide)] at hmem
    rcases hmem.2 with h1 | ⟨i, j, hij, hle⟩
    · exact elemMatrix_ne_one _ _ _ h1
    · rw [entry_elemMatrix] at hle; split_ifs at hle <;> omega
  have hr2 : generatingNumber ⊤ (fundamentalMonoid 3 2) ≤ 3 :=
    (generatingNumber_le_iff isUnipotentNumericalMonoid_fundamentalMonoid32 (by decide)).mpr
      fun A hA ↦ fundamentalMonoid_antitone (by decide : 2 ≤ 3) hA.1
  have hnot2 : ¬ (∀ A ∈ fundamentalMonoid 3 3, ∀ B ∈ fundamentalMonoid 3 2,
      A * B ∈ fundamentalMonoid 3 3) := by
    intro h
    have hB : u3 2 0 0 ∈ fundamentalMonoid 3 2 :=
      (u3_mem_fundamentalMonoid_iff (by decide) 2 0 0).mpr ⟨⟨by omega, by omega, by omega⟩,
        Or.inr (by omega)⟩
    have hbad := h 1 (fundamentalMonoid 3 3).one_mem (u3 2 0 0) hB
    rw [one_mul, u3_mem_fundamentalMonoid_iff (by decide)] at hbad; omega
  exact ⟨hS0, hr0, hnot0, ⟨fundamentalMonoid 3 2, 3,
    isUnipotentNumericalMonoid_fundamentalMonoid32, hprop2, hr2, hnot2⟩⟩

/-! ### 6. Disproof of Lemmas `L:mingens1` and `L:mingens2` when `1 ∈ I` -/

/-- Refutes the literal statements of Lemmas `L:mingens1` and `L:mingens2` when `1 ∈ I`: on
`n = 2`, `G = ⊤`, `S = U(2, ℕ)`, and `I = S`, `rightIdealMinGenSet I = {1}` is strictly
contained in `I \ (I* * S*)` (so `I \ (I* * S*)` is not minimal), while `Minimals_{≤_{S,l}} I*`
omits `1` and fails to generate `I`. -/
theorem disproof_lemma_mingens_with_one :
    let G : Subgroup (upperUnitriangularGroup (Fin 2) ℤ) := ⊤
    let S := natPoints G
    let I := selfRightIdeal (le_rfl : S ≤ natPoints G)
    let lit1 := (I : Set _) \ (starSet (I : Set _) * starSet (S : Set _))
    let lit2 := {A ∈ starSet (I : Set _) | ∀ B ∈ starSet (I : Set _), leftOrder S B A → B = A}
    (1 : upperUnitriangularGroup (Fin 2) ℤ) ∈ I ∧
      rightIdealMinGenSet I ⊂ lit1 ∧
      elemMatrix (0 : Fin 2) 1 (by decide) ∈ lit1 ∧
      elemMatrix (0 : Fin 2) 1 (by decide) ∉ rightIdealMinGenSet I ∧
      ¬ Minimal (IsRightIdealGenSet I) lit1 ∧
      (1 : upperUnitriangularGroup (Fin 2) ℤ) ∉ lit2 ∧
      ¬ IsRightIdealGenSet I lit2 := by
  intro G S I lit1 lit2
  have h1I : (1 : upperUnitriangularGroup (Fin 2) ℤ) ∈ I := by
    rw [← SetLike.mem_coe]; dsimp [I]; rw [coe_selfRightIdeal]; exact S.one_mem
  have hmin : rightIdealMinGenSet I = {1} :=
    rightIdealMinGenSet_selfRightIdeal (le_rfl : S ≤ natPoints G)
  have hE_I : elemMatrix (0 : Fin 2) 1 (by decide) ∈ I := by
    rw [← SetLike.mem_coe]; dsimp [I]; rw [coe_selfRightIdeal]
    exact mem_natPoints.mpr ⟨Subgroup.mem_top _, elemMatrix_mem_unipotentNatMonoid _ _ _⟩
  have hE_mem : elemMatrix (0 : Fin 2) 1 (by decide) ∈ lit1 := by
    refine ⟨hE_I, ?_⟩
    rintro ⟨X, hX, Y, hY, hEq⟩
    have hw := weight_mul_ge (mem_natPoints.mp (I.subset_natPoints (mem_starSet.mp hX).1)).2
      (mem_natPoints.mp (mem_starSet.mp hY).1).2
    have hpx := (weight_pos_iff
      (mem_natPoints.mp (I.subset_natPoints (mem_starSet.mp hX).1)).2).mpr (mem_starSet.mp hX).2
    have hpy := (weight_pos_iff
      (mem_natPoints.mp (mem_starSet.mp hY).1).2).mpr (mem_starSet.mp hY).2
    change X * Y = _ at hEq; rw [hEq, weight_elemMatrix] at hw; omega
  have hE_not : elemMatrix (0 : Fin 2) 1 (by decide) ∉ rightIdealMinGenSet I := by
    rw [hmin, Set.mem_singleton_iff]; exact elemMatrix_ne_one _ _ _
  have hsub : rightIdealMinGenSet I ⊆ lit1 := by
    rw [hmin, Set.singleton_subset_iff]
    refine ⟨h1I, ?_⟩
    rintro ⟨X, hX, Y, hY, hEq⟩
    exact (mem_starSet.mp hY).2 ((mul_eq_one_iff
      (mem_natPoints.mp (I.subset_natPoints (mem_starSet.mp hX).1)).2
      (mem_natPoints.mp (mem_starSet.mp hY).1).2).mp hEq).2
  have hss : rightIdealMinGenSet I ⊂ lit1 :=
    Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hE_not (hEq ▸ hE_mem)⟩
  have hnotmin : ¬ Minimal (IsRightIdealGenSet I) lit1 := fun hm ↦
    hss.ne ((minimal_isRightIdealGenSet_iff (fun _ h ↦ (mem_natPoints.mp h).2) I).mp hm).symm
  have h1not : (1 : upperUnitriangularGroup (Fin 2) ℤ) ∉ lit2 := fun h ↦ (mem_starSet.mp h.1).2 rfl
  have hnotgen : ¬ IsRightIdealGenSet I lit2 := by
    intro hgen
    have h1mul : (1 : upperUnitriangularGroup (Fin 2) ℤ) ∈ lit2 * (S : Set _) := by
      rw [((isRightIdealGenSet_iff I lit2).mp hgen).2]; exact h1I
    rcases Set.mem_mul.mp h1mul with ⟨X, hX, Y, hYS, hEq⟩
    exact (mem_starSet.mp hX.1).2 ((mul_eq_one_iff
      (mem_natPoints.mp (I.subset_natPoints (mem_starSet.mp hX.1).1)).2
      (mem_natPoints.mp hYS).2).mp hEq).1
  exact ⟨h1I, hss, hE_mem, hE_not, hnotmin, h1not, hnotgen⟩

/-! ### 7. Disproof of Corollary on `{A} ∪ Ap_t(S, A)` at `A = 1` -/

/-- Refutes the literal concluding corollary of Section `S:Apery` when `A = 1 ∈ S`: on `n = 2`,
`S = U(2, ℕ)`, `{1} ∪ Ap_t(S, 1) = {1}`, whose generated submonoid is `⊥ ≠ S`. -/
theorem disproof_cor_twoSidedApery_identity :
    let S := unipotentNatMonoid 2
    IsUnipotentNumericalMonoid ⊤ S ∧
      (1 : upperUnitriangularGroup (Fin 2) ℤ) ∈ S ∧
      ({(1 : upperUnitriangularGroup (Fin 2) ℤ)} ∪ twoSidedApery S 1 = {1}) ∧
      Submonoid.closure ({(1 : upperUnitriangularGroup (Fin 2) ℤ)} ∪ twoSidedApery S 1) = ⊥ ∧
      Submonoid.closure ({(1 : upperUnitriangularGroup (Fin 2) ℤ)} ∪ twoSidedApery S 1) ≠ S := by
  intro S
  have hS : IsUnipotentNumericalMonoid ⊤ S :=
    ⟨fun _ h ↦ mem_natPoints.mpr ⟨Subgroup.mem_top _, h⟩, by simp [S], fg_unipotentNatMonoid 2⟩
  have hAp : twoSidedApery S 1 = ∅ := by
    ext B; simp only [mem_twoSidedApery, inv_one, one_mul, mul_one, Set.mem_empty_iff_false,
      iff_false]; rintro ⟨hB, hnot, _⟩; exact hnot hB
  have hUnion : ({(1 : upperUnitriangularGroup (Fin 2) ℤ)} ∪ twoSidedApery S 1) = {1} := by
    rw [hAp, Set.union_empty]
  have hCl : Submonoid.closure
      ({(1 : upperUnitriangularGroup (Fin 2) ℤ)} ∪ twoSidedApery S 1) = ⊥ := by
    rw [hUnion, Submonoid.closure_singleton_one]
  have hne : Submonoid.closure
      ({(1 : upperUnitriangularGroup (Fin 2) ℤ)} ∪ twoSidedApery S 1) ≠ S := by
    rw [hCl]; intro hEq
    have hE : elemMatrix (0 : Fin 2) 1 (by decide) ∈
        (⊥ : Submonoid (upperUnitriangularGroup (Fin 2) ℤ)) := by
      rw [hEq]; exact elemMatrix_mem_unipotentNatMonoid _ _ _
    exact elemMatrix_ne_one _ _ _ (Submonoid.mem_bot.mp hE)
  exact ⟨hS, S.one_mem, hUnion, hCl, hne⟩

/-! ### 8. Disproof of Properness Omissions and `A ∉ I*` vs `A ∉ I` -/

/-- Refutes the literal omissions of `S ≠ G(ℕ)` in `S:Frobenius`, `intro:T6`, `intro:T2`, and
`T:PF_Apery` on `n = 2, G = ⊤, S = G(ℕ)`, together with the `A ∉ I*` vs `A ∉ I` slip in
`S:Frobenius` and `S:Pseudo` on `I = S`. -/
theorem disproof_properness_omissions :
    let G : Subgroup (upperUnitriangularGroup (Fin 2) ℤ) := ⊤
    let S := natPoints G
    let A := elemMatrix (0 : Fin 2) 1 (by decide) ^ 2
    let B := elemMatrix (0 : Fin 2) 1 (by decide)
    (IsUnipotentNumericalMonoid G S ∧ IsIrreducible G S ∧
      twoSidedFrobenius G (S : Set _) = ∅ ∧
      (twoSidedFrobenius G (S : Set _)).ncard = 0 ∧
      (twoSidedFrobenius G (S : Set _)).ncard ≠ 1 ∧
      (natPoints G : Set _) \ (S : Set (upperUnitriangularGroup (Fin 2) ℤ)) = ∅ ∧
      ¬ ∃ M : IdempotentTorsion G S,
        M.1.1 ≠ selfTwoSidedIdeal (le_rfl : S ≤ natPoints G)) ∧
    (A ∈ starSet (S : Set _) ∧ B ∈ maxLeft S (leftApery S A) ∧
      A⁻¹ * B ∉ natPoints G ∧
      twoSidedPseudoFrobenius G S (S : Set _) ≠
        ((fun X ↦ A⁻¹ * X) '' maxLeft S (leftApery S A)) ∩
          ((fun X ↦ X * A⁻¹) '' maxRight S (rightApery S A))) ∧
    (let S2 := unipotentNatMonoid 2;
      (1 : upperUnitriangularGroup (Fin 2) ℤ) ∈
        {X ∈ natPoints G | X ∉ starSet (S2 : Set _) ∧ ∀ C ∈ starSet (S2 : Set _), X * C ∈ S2} ∧
      (1 : upperUnitriangularGroup (Fin 2) ℤ) ∉ leftFrobenius G (S2 : Set _) ∧
      (1 : upperUnitriangularGroup (Fin 2) ℤ) ∉ leftPseudoFrobenius G S2 (S2 : Set _)) := by
  intro G S A B
  have hS : IsUnipotentNumericalMonoid G S :=
    ⟨le_rfl, by dsimp [S]; simp, by
      rw [show S = unipotentNatMonoid 2 from natPoints_top 2]; exact fg_unipotentNatMonoid 2⟩
  have hIrr : IsIrreducible G S := (isIrreducible_def G S).mpr ⟨hS, fun T₁ _ hT₁ _ hST₁ _ _ ↦
    hST₁.ne' (le_antisymm hT₁.le_natPoints hST₁.le)⟩
  have hFt : twoSidedFrobenius G (S : Set _) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun X hX ↦
    (mem_twoSidedFrobenius.mp hX).2.1 (mem_twoSidedFrobenius.mp hX).1
  have hgaps : (natPoints G : Set _) \ (S : Set (upperUnitriangularGroup (Fin 2) ℤ)) = ∅ := by
    dsimp [S]; simp
  have hnoIdem : ¬ ∃ M : IdempotentTorsion G S,
      M.1.1 ≠ selfTwoSidedIdeal (le_rfl : S ≤ natPoints G) := by
    rintro ⟨M, hne⟩; apply hne; ext X
    exact ⟨fun hX ↦ by
        rw [← SetLike.mem_coe, coe_selfTwoSidedIdeal]; exact M.1.1.subset_natPoints hX,
      fun hX ↦ M.1.subset_val (by rwa [← SetLike.mem_coe, coe_selfTwoSidedIdeal] at hX)⟩
  have hA : A ∈ starSet (S : Set _) := by
    refine mem_starSet.mpr ⟨mem_natPoints.mpr ⟨Subgroup.mem_top _,
      pow_mem (elemMatrix_mem_unipotentNatMonoid _ _ _) 2⟩, fun h1 ↦ ?_⟩
    have hent := congrArg (fun M ↦ entry M 0 1) h1
    rw [pow_elemMatrix01_fin2_entry 2, entry_one] at hent; norm_num at hent
  have hB_ap : B ∈ leftApery S A := by
    refine mem_leftApery.mpr ⟨mem_natPoints.mpr ⟨Subgroup.mem_top _,
      elemMatrix_mem_unipotentNatMonoid _ _ _⟩, fun hmem ↦ ?_⟩
    have hnn := mem_unipotentNatMonoid.mp (mem_natPoints.mp hmem).2 0 1
    rw [entry_mul_fin2, entry_inv_fin2, pow_elemMatrix01_fin2_entry 2, entry_elemMatrix] at hnn
    norm_num at hnn
  have hB_maxL : B ∈ maxLeft S (leftApery S A) := by
    refine mem_maxLeft.mpr ⟨hB_ap, fun Y hY hord ↦ ?_⟩
    rcases mem_leftApery.mp hY with ⟨hYS, hAY⟩
    have hYnn := mem_unipotentNatMonoid_fin2.mp (mem_natPoints.mp hYS).2
    have hAYlt : entry (A⁻¹ * Y) 0 1 < 0 := by
      by_contra hge; push Not at hge
      exact hAY (mem_natPoints.mpr ⟨Subgroup.mem_top _, mem_unipotentNatMonoid_fin2.mpr hge⟩)
    rw [entry_mul_fin2, entry_inv_fin2, pow_elemMatrix01_fin2_entry 2] at hAYlt
    have hBYge : 0 ≤ entry (B⁻¹ * Y) 0 1 :=
      mem_unipotentNatMonoid_fin2.mp (mem_natPoints.mp (leftOrder_iff.mp hord)).2
    rw [entry_mul_fin2, entry_inv_fin2, entry_elemMatrix] at hBYge; norm_num at hBYge
    have hY01 : entry Y 0 1 = 1 := by omega
    exact ext_entry_fin2 (by rw [hY01, entry_elemMatrix]; norm_num)
  have hcomm : ∀ X Y : upperUnitriangularGroup (Fin 2) ℤ, X * Y = Y * X := fun X Y ↦
    ext_entry_fin2 (by rw [entry_mul_fin2, entry_mul_fin2, add_comm])
  have hB_maxR : B ∈ maxRight S (rightApery S A) := by
    refine mem_maxRight.mpr ⟨mem_rightApery.mpr
      ⟨(mem_leftApery.mp hB_ap).1, by rw [hcomm]; exact (mem_leftApery.mp hB_ap).2⟩,
      fun Y hY hord ↦ ?_⟩
    refine (mem_maxLeft.mp hB_maxL).2 Y (mem_leftApery.mpr
      ⟨(mem_rightApery.mp hY).1, by rw [hcomm]; exact (mem_rightApery.mp hY).2⟩) ?_
    rw [leftOrder_iff]; rw [rightOrder_iff] at hord; rwa [hcomm B⁻¹ Y]
  have hnotN : A⁻¹ * B ∉ natPoints G := by
    intro hmem
    have hnn := mem_unipotentNatMonoid.mp (mem_natPoints.mp hmem).2 0 1
    rw [entry_mul_fin2, entry_inv_fin2, pow_elemMatrix01_fin2_entry 2, entry_elemMatrix] at hnn
    norm_num at hnn
  have hPF_ne : twoSidedPseudoFrobenius G S (S : Set _) ≠
      ((fun X ↦ A⁻¹ * X) '' maxLeft S (leftApery S A)) ∩
        ((fun X ↦ X * A⁻¹) '' maxRight S (rightApery S A)) := by
    intro hEq
    have hin : A⁻¹ * B ∈ twoSidedPseudoFrobenius G S (S : Set _) := by
      rw [hEq]; exact ⟨⟨B, hB_maxL, rfl⟩, ⟨B, hB_maxR, hcomm B A⁻¹⟩⟩
    exact hnotN (mem_twoSidedPseudoFrobenius.mp hin).1
  have hS2_lit : (1 : upperUnitriangularGroup (Fin 2) ℤ) ∈
      {X ∈ natPoints G | X ∉ starSet (unipotentNatMonoid 2 : Set _) ∧
        ∀ C ∈ starSet (unipotentNatMonoid 2 : Set _), X * C ∈ unipotentNatMonoid 2} :=
    ⟨(natPoints G).one_mem, fun h ↦ (mem_starSet.mp h).2 rfl,
      fun C hC ↦ by simpa using (mem_starSet.mp hC).1⟩
  have h1notFl : (1 : upperUnitriangularGroup (Fin 2) ℤ) ∉
      leftFrobenius G (unipotentNatMonoid 2 : Set _) := fun h ↦
    (mem_leftFrobenius.mp h).2.1 (one_mem _)
  have h1notPFl : (1 : upperUnitriangularGroup (Fin 2) ℤ) ∉
      leftPseudoFrobenius G (unipotentNatMonoid 2) (unipotentNatMonoid 2 : Set _) := fun h ↦
    (mem_leftPseudoFrobenius.mp h).2.1 (one_mem _)
  exact ⟨⟨hS, hIrr, hFt, by rw [hFt, Set.ncard_empty], by rw [hFt, Set.ncard_empty]; omega,
    hgaps, hnoIdem⟩, ⟨hA, hB_maxL, hnotN, hPF_ne⟩, ⟨hS2_lit, h1notFl, h1notPFl⟩⟩

/-! ### 9. Correction of Example `E:subtleexample0` (`F_r(S)`) -/

private def listN0 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (1, 1, 1), (1, 2, 1), (1, 2, 2), (2, 0, 1), (2, 0, 2), (2, 1, 1)]

private noncomputable def subtle0 : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) :=
  submonoidOfRectBox 3 3 3 listN0 (by decide) (by decide)

private theorem u3_nat_mem_subtle0_iff (a b c : ℕ) :
    u3 a b c ∈ subtle0 ↔ 3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c ∨ (a, b, c) ∈ listN0 := by
  rw [subtle0, u3_nat_mem_submonoidOfRectBox_iff, inRectBoxBool]
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]

private theorem rightFrobenius_subtle0 :
    rightFrobenius ⊤ (subtle0 : Set _) = {u3 0 2 2, u3 1 1 2, u3 2 2 2} := by
  have hFr_bool : (rectBoxList 3 3 3).all (fun t ↦
      decide (t ∉ listN0 ∧ (rectBoxList 3 3 3).all (fun x ↦ decide (x = (0, 0, 0)) ||
        inRectBoxBool 3 3 3 listN0 (x.1 + t.1) (x.2.1 + t.2.1 + x.1 * t.2.2) (x.2.2 + t.2.2))) ==
      decide (t ∈ [(0, 2, 2), (1, 1, 2), (2, 2, 2)])) = true := by decide
  ext A
  rw [subtle0, mem_rightFrobenius_submonoidOfRectBox_iff]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, rfl, hnotL, hall⟩
    have heq := List.all_eq_true.mp hFr_bool (a, b, c) (mem_rectBoxList.mpr ⟨ha, hb, hc⟩)
    simp only [beq_iff_eq, decide_eq_decide, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at heq
    rcases heq.mp ⟨hnotL, hall⟩ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 2, 2, by decide, by decide, by decide, rfl, by decide, by decide⟩
    · exact ⟨1, 1, 2, by decide, by decide, by decide, rfl, by decide, by decide⟩
    · exact ⟨2, 2, 2, by decide, by decide, by decide, rfl, by decide, by decide⟩

private theorem rightFrobenius_subtle0_ncard :
    (rightFrobenius ⊤ (subtle0 : Set (upperUnitriangularGroup (Fin 3) ℤ))).ncard = 3 := by
  rw [rightFrobenius_subtle0]
  have h01 : u3 0 2 2 ∉ ({u3 1 1 2, u3 2 2 2} : Set _) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, u3_inj]; omega
  have h12 : u3 1 1 2 ≠ u3 2 2 2 := by rw [ne_eq, u3_inj]; omega
  rw [Set.ncard_insert_of_notMem h01 (Set.toFinite _), Set.ncard_pair h12]

private theorem subtle0_ne_natPoints : subtle0 ≠ natPoints ⊤ := fun hEq ↦ by
  have h112 : u3 1 1 2 ∈ natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ)) :=
    mem_natPoints.mpr ⟨Subgroup.mem_top _, (u3_mem_unipotentNatMonoid_iff _ _ _).mpr (by omega)⟩
  rw [← hEq] at h112
  have h' : u3 (1 : ℕ) (1 : ℕ) (2 : ℕ) ∈ subtle0 := by simpa using h112
  rw [u3_nat_mem_subtle0_iff] at h'; revert h'; decide

/-- Corrects Example `E:subtleexample0`: for `S = N₀ ∪ U(3, ℕ)_3`, the matrix `u3 1 1 2` belongs
to `F_r(S)` (making `|F_r(S)| = 3`), whereas the paper lists only `{u3 0 2 2, u3 2 2 2}`. -/
theorem disproof_example_E_subtleexample0_Fr :
    ∃ S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ),
      IsUnipotentNumericalMonoid ⊤ S ∧
      (∀ A ∈ unipotentNatMonoid 3,
        A ∈ S ↔ A ∈ fundamentalMonoid 3 3 ∨
          (entry A 0 1, entry A 0 2, entry A 1 2) ∈
            ([(0, 0, 0), (1, 1, 1), (1, 2, 1), (1, 2, 2),
              (2, 0, 1), (2, 0, 2), (2, 1, 1)] : List (ℤ × ℤ × ℤ))) ∧
      (∃ X ∈ rightFrobenius ⊤ (S : Set (upperUnitriangularGroup (Fin 3) ℤ)),
        entry X 0 1 = 1 ∧ entry X 0 2 = 1 ∧ entry X 1 2 = 2 ∧
        (entry X 0 1, entry X 0 2, entry X 1 2) ≠ (0, 2, 2) ∧
        (entry X 0 1, entry X 0 2, entry X 1 2) ≠ (2, 2, 2)) ∧
      (¬ ∀ A ∈ rightFrobenius ⊤ (S : Set (upperUnitriangularGroup (Fin 3) ℤ)),
        (entry A 0 1, entry A 0 2, entry A 1 2) = (0, 2, 2) ∨
        (entry A 0 1, entry A 0 2, entry A 1 2) = (2, 2, 2)) ∧
      (rightFrobenius ⊤ (S : Set (upperUnitriangularGroup (Fin 3) ℤ))).ncard = 3 := by
  have hS : IsUnipotentNumericalMonoid ⊤ subtle0 := isUnipotentNumericalMonoid_submonoidOfRectBox
  have hmem_iff : ∀ A ∈ unipotentNatMonoid 3,
      A ∈ subtle0 ↔ A ∈ fundamentalMonoid 3 3 ∨
        (entry A 0 1, entry A 0 2, entry A 1 2) ∈
          ([(0, 0, 0), (1, 1, 1), (1, 2, 1), (1, 2, 2),
            (2, 0, 1), (2, 0, 2), (2, 1, 1)] : List (ℤ × ℤ × ℤ)) := by
    intro A hAU
    rcases exists_nat_u3 hAU with ⟨a, b, c, rfl⟩
    rw [u3_nat_mem_subtle0_iff, u3_mem_fundamentalMonoid_iff (by decide)]
    simp only [entry_u3_01, entry_u3_02, entry_u3_12, listN0, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    have hnn : 0 ≤ (a : ℤ) ∧ 0 ≤ (b : ℤ) ∧ 0 ≤ (c : ℤ) :=
      ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩
    constructor
    · rintro (ha | hb | hc | h)
      · exact Or.inl ⟨hnn, Or.inr (Or.inl (by omega))⟩
      · exact Or.inl ⟨hnn, Or.inr (Or.inr (Or.inl (by omega)))⟩
      · exact Or.inl ⟨hnn, Or.inr (Or.inr (Or.inr (by omega)))⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
    · rintro (⟨_, ⟨h1, h2, h3⟩ | ha | hb | hc⟩ | h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · norm_cast at h
        rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  have h112 : u3 1 1 2 ∈ rightFrobenius ⊤ (subtle0 : Set (upperUnitriangularGroup (Fin 3) ℤ)) := by
    rw [rightFrobenius_subtle0]; exact Or.inr (Or.inl rfl)
  have hnot_pair : ¬ ∀ A ∈ rightFrobenius ⊤ (subtle0 : Set (upperUnitriangularGroup (Fin 3) ℤ)),
      (entry A 0 1, entry A 0 2, entry A 1 2) = (0, 2, 2) ∨
      (entry A 0 1, entry A 0 2, entry A 1 2) = (2, 2, 2) := by
    intro h
    have hbad := h (u3 1 1 2) h112
    rw [entry_u3_01, entry_u3_02, entry_u3_12] at hbad
    rcases hbad with hbad | hbad <;> simp only [Prod.mk.injEq] at hbad <;> omega
  exact ⟨subtle0, hS, hmem_iff, ⟨u3 1 1 2, h112, entry_u3_01 1 1 2, entry_u3_02 1 1 2,
      entry_u3_12 1 1 2, by rw [entry_u3_01, entry_u3_02, entry_u3_12]; decide,
      by rw [entry_u3_01, entry_u3_02, entry_u3_12]; decide⟩,
    hnot_pair, rightFrobenius_subtle0_ncard⟩

/-! ### 10. Joint Non-Vacuity Verification -/

/-- Jointly verifies that all counterexample monoids inhabit `IsUnipotentNumericalMonoid` on
canonical `upperUnitriangularGroup (Fin n) ℤ`. -/
theorem nonvacuity_errata_witnesses :
    (∃ S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ),
      IsUnipotentNumericalMonoid ⊤ S ∧ IsIrreducible ⊤ S ∧ IsSymmetric ⊤ S ∧
      ¬ IsStronglySymmetric ⊤ S ∧ ¬ IsStronglyPseudoSymmetric ⊤ S) ∧
    (∃ S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ),
      IsUnipotentNumericalMonoid ⊤ S ∧ IsIrreducible ⊤ S ∧
      ¬ IsSymmetric ⊤ S ∧ ¬ IsPseudoSymmetric ⊤ S) ∧
    (∃ S : Submonoid (upperUnitriangularGroup (Fin 2) ℤ),
      IsUnipotentNumericalMonoid (parabolicSubgroup 2) S ∧
      IsStronglySymmetric (parabolicSubgroup 2) S ∧
      genus (parabolicSubgroup 2) S = 1) ∧
    (∃ S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ),
      IsUnipotentNumericalMonoid (parabolicSubgroup 3) S ∧
      IsStronglySymmetric (parabolicSubgroup 3) S ∧
      genus (parabolicSubgroup 3) S = 8) ∧
    IsUnipotentNumericalMonoid (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ))
      (natPoints ⊤) ∧
    IsUnipotentNumericalMonoid (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ))
      (fundamentalMonoid 3 2) ∧
    IsUnipotentNumericalMonoid (⊤ : Subgroup (upperUnitriangularGroup (Fin 2) ℤ))
      (unipotentNatMonoid 2) ∧
    (∃ S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ),
      IsUnipotentNumericalMonoid ⊤ S ∧ S ≠ natPoints ⊤ ∧
      (rightFrobenius ⊤ (S : Set (upperUnitriangularGroup (Fin 3) ℤ))).ncard = 3) ∧
    (∃ (G_C : Subgroup (upperUnitriangularGroup (Fin 6) ℂ))
        (S : Submonoid (upperUnitriangularGroup (Fin 6) ℤ))
        (C : upperUnitriangularGroup (Fin 6) ℤ),
        let G := intPoints G_C
        IsUnipotentNumericalMonoid G S ∧ (natPoints G).FG ∧
          Subgroup.closure (natPoints G : Set _) = G ∧ S ≠ natPoints G ∧
          IsStronglySymmetric G S ∧ C ∈ twoSidedFrobenius G (S : Set _)) ∧
    (∃ (G_C : Subgroup (upperUnitriangularGroup (Fin 5) ℂ))
        (S : Submonoid (upperUnitriangularGroup (Fin 5) ℤ))
        (A : upperUnitriangularGroup (Fin 5) ℤ),
        let G := intPoints G_C
        IsUnipotentNumericalMonoid G S ∧ (natPoints G).FG ∧
          Subgroup.closure (natPoints G : Set _) = G ∧ S ≠ natPoints G ∧
          A ∈ starSet (S : Set _)) := by
  have hg2 : genus (parabolicSubgroup 2) ceCube2 = 1 := by
    rw [genus_def, gaps_ceCube2, Set.ncard_singleton]
  exact ⟨⟨subtle1, isUnipotentNumericalMonoid_submonoidOfRectBox, isIrreducible_subtle1,
      isSymmetric_subtle1, not_isStronglySymmetric_subtle1,
      not_isStronglyPseudoSymmetric_subtle1⟩,
    ⟨ceT7, isUnipotentNumericalMonoid_submonoidOfRectBox, isIrreducible_ceT7,
      not_isSymmetric_ceT7, not_isPseudoSymmetric_ceT7⟩,
    ⟨ceCube2, isUnipotentNumericalMonoid_ceCube2, isStronglySymmetric_ceCube2, hg2⟩,
    ⟨ceCube3, isUnipotentNumericalMonoid_ceCube3, isStronglySymmetric_ceCube3, genus_ceCube3⟩,
    disproof_example_E2_fundamental.1,
    isUnipotentNumericalMonoid_fundamentalMonoid32,
    disproof_cor_twoSidedApery_identity.1,
    ⟨subtle0, isUnipotentNumericalMonoid_submonoidOfRectBox, subtle0_ne_natPoints,
      rightFrobenius_subtle0_ncard⟩,
    nonvacuity_subgroup_errata.1,
    nonvacuity_subgroup_errata.2⟩

end Papers.arxiv_2407_06319
