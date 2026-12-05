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

public import Papers.arxiv_2407_06319.SpecialGaps
public import Papers.arxiv_2407_06319.OrderIdeals

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Examples of Unipotent Numerical Monoids in Rank 3

This module provides explicit matrix constructors `u3` and `p3` for `U(3, ℤ)` and `P(3, ℤ)` and
formalizes eight concrete examples from Mahir Bilen Can and Naufil Sakran, *Irreducible Unipotent
Numerical Monoids*, `arXiv:2407.06319`, under standard Lean axioms.

## Main declarations

* `u3`, `p3`: coordinate constructors for `U(3, ℤ)` and `P(3, ℤ)` with algebraic and membership
  simp APIs.
* `example_E1_self_and_star`, `example_E1_parabolic_witness`: relative right ideals `S` and `S*`.
* `example_E2_fundamental_star`: ideal property of punctured fundamental monoids `U(3, ℕ)_2*`.
* `S_Fnec`, `S_Fnec1`, `S_Fnec2`, `example_F_necessary`: reducible monoid in `P(3, ℕ)` with
  `|F_t(S)| = 2` hitting every gap.
* `hasseT₀` .. `hasseT₆`, `hasseI_right`, `example_F_2nd_hasse`: classification and Hasse diagram
  of the torsion monoid and idempotent lattice of `P(3, ℕ)_2`.
* `S_subtle0`, `example_E_subtleexample0`: rank-3 example where `F_l(S) ≠ F_r(S)`.
* `S_linearly`, `example_E_linearly`: weight-defined parabolic monoid with `PF_t(S) = F_t(S)`.
* `S_subtle1`, `isUnipotentNumericalMonoid_S_subtle1`, `example_E_subtleexample1`: irreducible
  monoid with `|F_t(S)| = 1` and `PF_l(S) ≠ PF_r(S)`.
* `S_subtle2`, `example_E_subtleexample2`: reducible monoid with `n(S) = g(S) = 32`.

## Source correspondence

Formalizes Examples `E1:SandS^*`, `E2:fundamental`, `F:necessary`, `F:2nd` / `F:Hasse`,
`E:subtleexample0`, `E:linearly` / `F:S3`, `E:subtleexample1`, and `E:subtleexample2` of
Mahir Bilen Can and Naufil Sakran, *Irreducible Unipotent Numerical Monoids*, `arXiv:2407.06319`.

## Formalization Notes

1. Example `E2:fundamental` omits puncturing `U(n, ℕ)_k* = U(n, ℕ)_k \ {1}` (disproved in
   `Errata.lean`); here we instantiate the repaired theorem `fundamentalMonoid_star_ideal`.
2. Examples `E:subtleexample0`, `E:subtleexample1`, and `E:subtleexample2` write `U(2, ℕ)_k` as a
   typographical slip for `U(3, ℕ)_k` inside `U(3, ℕ)`.
3. Example `E:subtleexample0` omits `u3 1 1 2` from the listed right Frobenius set `F_r(S)`.
-/

public section

namespace Papers.arxiv_2407_06319

open Matrix TauCeti
open scoped Pointwise

/-! ### Explicit Coordinate Helpers for `U(3, ℤ)` and `P(3, ℤ)` -/

/-- Construct an element of `U(3, ℤ)` from its three strictly upper-triangular entries
`a = M_{0,1}`, `b = M_{0,2}`, `c = M_{1,2}`. -/
noncomputable def u3 (a b c : ℤ) : upperUnitriangularGroup (Fin 3) ℤ :=
  ofMatrix !![1, a, b; 0, 1, c; 0, 0, 1] (by
    rw [Matrix.isUpperUnitriangular_def]
    refine ⟨fun i j hji ↦ ?_, fun i ↦ by fin_cases i <;> rfl⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd hji (by decide) | rfl)

@[simp] theorem entry_u3_01 (a b c : ℤ) : entry (u3 a b c) 0 1 = a := by simp [u3]
@[simp] theorem entry_u3_02 (a b c : ℤ) : entry (u3 a b c) 0 2 = b := by simp [u3]
@[simp] theorem entry_u3_12 (a b c : ℤ) : entry (u3 a b c) 1 2 = c := by simp [u3]

/-- Every element of `U(3, ℤ)` is determined by its `(0, 1)`, `(0, 2)`, and `(1, 2)` entries. -/
theorem eq_u3 (A : upperUnitriangularGroup (Fin 3) ℤ) :
    A = u3 (entry A 0 1) (entry A 0 2) (entry A 1 2) := by
  apply ext_entry
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

@[simp]
theorem u3_inj (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    u3 a₁ b₁ c₁ = u3 a₂ b₂ c₂ ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using congrArg (fun M ↦ entry M 0 1) h
  · simpa using congrArg (fun M ↦ entry M 0 2) h
  · simpa using congrArg (fun M ↦ entry M 1 2) h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

@[simp]
theorem u3_one : u3 0 0 0 = 1 := by
  apply ext_entry
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp

@[simp]
theorem u3_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    u3 a₁ b₁ c₁ * u3 a₂ b₂ c₂ = u3 (a₁ + a₂) (b₁ + b₂ + a₁ * c₂) (c₁ + c₂) := by
  apply ext_entry
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | (rw [entry_mul]; simp [u3, Fin.sum_univ_three]; ring)

@[simp]
theorem u3_inv (a b c : ℤ) : (u3 a b c)⁻¹ = u3 (-a) (a * c - b) (-c) := by
  rw [inv_eq_iff_mul_eq_one, u3_mul]
  convert u3_one using 2 <;> ring

theorem weight_u3 (a b c : ℤ) : weight (u3 a b c) = a.toNat + b.toNat + c.toNat := by
  rw [weight_def]
  simp only [Fin.sum_univ_three, Fin.isValue]
  have hlt : ∀ i j : Fin 3, (i < j ↔ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2)) :=
    by decide
  simp [hlt]

theorem u3_mem_unipotentNatMonoid_iff (a b c : ℤ) :
    u3 a b c ∈ unipotentNatMonoid 3 ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := by
  rw [mem_unipotentNatMonoid_iff_lt]
  constructor
  · intro h
    exact ⟨by simpa using h 0 1 (by decide), by simpa using h 0 2 (by decide),
      by simpa using h 1 2 (by decide)⟩
  · rintro ⟨ha, hb, hc⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all

@[simp]
theorem forall_entry_u3_nonneg (a b c : ℤ) :
    (∀ i j : Fin 3, 0 ≤ entry (u3 a b c) i j) ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := by
  rw [← mem_unipotentNatMonoid, u3_mem_unipotentNatMonoid_iff]

theorem u3_mem_fundamentalMonoid_iff {k : ℕ} (hk : 2 ≤ k) (a b c : ℤ) :
    u3 a b c ∈ fundamentalMonoid 3 k ↔
      (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∧
        ((a = 0 ∧ b = 0 ∧ c = 0) ∨ (k : ℤ) ≤ a ∨ (k : ℤ) ≤ b ∨ (k : ℤ) ≤ c) := by
  rw [mem_fundamentalMonoid_iff_of_two_le hk, u3_mem_unipotentNatMonoid_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← u3_one, u3_inj]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, j, hij, h⟩
    fin_cases i <;> fin_cases j
    all_goals first | exact absurd hij (by decide) | (simp at h; tauto)
  · rintro (h | h | h)
    · exact ⟨0, 1, by decide, by simpa using h⟩
    · exact ⟨0, 2, by decide, by simpa using h⟩
    · exact ⟨1, 2, by decide, by simpa using h⟩

/-- Construct an element of the parabolic subgroup `P(3, ℤ)` from its first-row entries `a, b`. -/
noncomputable def p3 (a b : ℤ) : upperUnitriangularGroup (Fin 3) ℤ := u3 a b 0

theorem p3_def (a b : ℤ) : p3 a b = u3 a b 0 := by rfl

@[simp] theorem entry_p3_01 (a b : ℤ) : entry (p3 a b) 0 1 = a := by simp [p3_def]
@[simp] theorem entry_p3_02 (a b : ℤ) : entry (p3 a b) 0 2 = b := by simp [p3_def]
@[simp] theorem entry_p3_12 (a b : ℤ) : entry (p3 a b) 1 2 = 0 := by simp [p3_def]

@[simp]
theorem entry_p3_of_pos (a b : ℤ) {i j : Fin 3} (hi : 0 < i) (hij : i < j) :
    entry (p3 a b) i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [p3_def] at hi hij ⊢

@[simp] theorem p3_one : p3 0 0 = 1 := by simp [p3_def]
@[simp] theorem p3_mul (a₁ b₁ a₂ b₂ : ℤ) : p3 a₁ b₁ * p3 a₂ b₂ = p3 (a₁ + a₂) (b₁ + b₂) := by
  simp [p3_def]
@[simp] theorem p3_inv (a b : ℤ) : (p3 a b)⁻¹ = p3 (-a) (-b) := by simp [p3_def]
@[simp] theorem p3_inj (a₁ b₁ a₂ b₂ : ℤ) : p3 a₁ b₁ = p3 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  simp [p3_def]

@[simp]
theorem forall_entry_p3_nonneg (a b : ℤ) :
    (∀ i j : Fin 3, 0 ≤ entry (p3 a b) i j) ↔ 0 ≤ a ∧ 0 ≤ b := by
  simp [p3_def]

theorem eq_p3 {A : upperUnitriangularGroup (Fin 3) ℤ} (hA : A ∈ parabolicSubgroup 3) :
    A = p3 (entry A 0 1) (entry A 0 2) := by
  have hc : entry A 1 2 = 0 := mem_parabolicSubgroup.mp hA 1 2 (by decide) (by decide)
  rw [p3_def, ← hc]
  exact eq_u3 A

theorem weight_p3 (a b : ℤ) : weight (p3 a b) = a.toNat + b.toNat := by
  rw [p3_def, weight_u3]; simp

theorem p3_mem_parabolicSubgroup (a b : ℤ) : p3 a b ∈ parabolicSubgroup 3 := by
  rw [mem_parabolicSubgroup, p3_def]
  intro i j hi hij
  fin_cases i <;> fin_cases j <;> simp at hi hij ⊢

theorem p3_mem_natPoints_parabolic (a b : ℤ) :
    p3 a b ∈ natPoints (parabolicSubgroup 3) ↔ 0 ≤ a ∧ 0 ≤ b := by
  rw [mem_natPoints]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨p3_mem_parabolicSubgroup a b, ?_⟩⟩
  · rw [p3_def, u3_mem_unipotentNatMonoid_iff] at h
    exact ⟨h.2.1, h.2.2.1⟩
  · rw [p3_def, u3_mem_unipotentNatMonoid_iff]
    exact ⟨h.1, h.2, le_rfl⟩

theorem p3_mem_parabolicFundamentalMonoid_iff {k : ℕ} (hk : 2 ≤ k) (a b : ℤ) :
    p3 a b ∈ parabolicFundamentalMonoid 3 k ↔
      (0 ≤ a ∧ 0 ≤ b) ∧ ((a = 0 ∧ b = 0) ∨ (k : ℤ) ≤ a ∨ (k : ℤ) ≤ b) := by
  rw [mem_parabolicFundamentalMonoid, p3_def, u3_mem_fundamentalMonoid_iff hk]
  have hp : u3 a b 0 ∈ parabolicSubgroup 3 := p3_mem_parabolicSubgroup a b
  have hk0 : k ≠ 0 := by omega
  simp [hp, hk0]

/-! ### Private Helpers for Rank-3 Unipotent and Parabolic Monoids -/

private theorem exists_nat_u3 {A : upperUnitriangularGroup (Fin 3) ℤ}
    (hA : A ∈ unipotentNatMonoid 3) : ∃ a b c : ℕ, A = u3 a b c := by
  have h := mem_unipotentNatMonoid.mp hA
  refine ⟨(entry A 0 1).toNat, (entry A 0 2).toNat, (entry A 1 2).toNat, ?_⟩
  conv_lhs => rw [eq_u3 A]
  simp [Int.toNat_of_nonneg (h 0 1), Int.toNat_of_nonneg (h 0 2), Int.toNat_of_nonneg (h 1 2)]

private theorem exists_nat_p3 {A : upperUnitriangularGroup (Fin 3) ℤ}
    (hA : A ∈ natPoints (parabolicSubgroup 3)) : ∃ a b : ℕ, A = p3 a b := by
  rcases mem_natPoints.mp hA with ⟨hAP, hAU⟩
  have h := mem_unipotentNatMonoid.mp hAU
  refine ⟨(entry A 0 1).toNat, (entry A 0 2).toNat, ?_⟩
  conv_lhs => rw [eq_p3 hAP]
  simp [Int.toNat_of_nonneg (h 0 1), Int.toNat_of_nonneg (h 0 2)]

private theorem u3_nat_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ℕ) :
    u3 a₁ b₁ c₁ * u3 a₂ b₂ c₂ =
      u3 ((a₁ + a₂ : ℕ) : ℤ) ((b₁ + b₂ + a₁ * c₂ : ℕ) : ℤ) ((c₁ + c₂ : ℕ) : ℤ) := by
  rw [u3_mul]; push_cast; rfl

private theorem isUnipotentNumericalMonoid_parabolic_of_finite_gaps
    {S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ)}
    (hSle : S ≤ natPoints (parabolicSubgroup 3))
    (hfin : ((natPoints (parabolicSubgroup 3) : Set (upperUnitriangularGroup (Fin 3) ℤ)) \
      (S : Set (upperUnitriangularGroup (Fin 3) ℤ))).Finite) :
    IsUnipotentNumericalMonoid (parabolicSubgroup 3) S :=
  ⟨hSle, hfin, fg_of_finite_gaps (fg_natPoints_parabolicSubgroup 3) hSle hfin⟩

private theorem isUnipotentNumericalMonoid_top_of_fundamental_le
    {S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ)}
    (hSle : S ≤ unipotentNatMonoid 3) {k : ℕ} (hfk : fundamentalMonoid 3 k ≤ S) :
    IsUnipotentNumericalMonoid ⊤ S := by
  have hSnat : S ≤ natPoints ⊤ := fun A hA ↦ mem_natPoints.mpr ⟨Subgroup.mem_top _, hSle hA⟩
  have hfin : ((natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ)) :
      Set (upperUnitriangularGroup (Fin 3) ℤ)) \
      (S : Set (upperUnitriangularGroup (Fin 3) ℤ))).Finite := by
    rw [natPoints_top]
    exact (fundamentalMonoid_finite_compl 3 k).subset fun A ⟨hAU, hAS⟩ ↦
      ⟨hAU, fun hAf ↦ hAS (hfk hAf)⟩
  refine ⟨hSnat, hfin, fg_of_finite_gaps ?_ hSnat hfin⟩
  rw [natPoints_top]; exact fg_unipotentNatMonoid 3

private theorem generatingNumber_eq_of_fundamental_le
    {S : Submonoid (upperUnitriangularGroup (Fin 3) ℤ)}
    (hS : IsUnipotentNumericalMonoid ⊤ S) {k : ℕ} (hk : 2 ≤ k)
    (hfk : fundamentalMonoid 3 k ≤ S) (hnot : u3 (k - 1 : ℕ) 0 0 ∉ S) :
    generatingNumber ⊤ S = k := by
  have hle : generatingNumber ⊤ S ≤ k :=
    (generatingNumber_le_iff hS (by omega)).mpr fun A hA ↦ hfk hA.1
  have hge : k ≤ generatingNumber ⊤ S := by
    by_contra hlt
    push Not at hlt
    have hfk1 : fundamentalMonoid 3 (k - 1) ⊓ ⊤ ≤ S :=
      (generatingNumber_le_iff hS (by omega)).mp (by omega)
    apply hnot
    refine hfk1 ⟨mem_fundamentalMonoid.mpr ⟨?_, Or.inr ⟨0, 1, ?_⟩⟩, Subgroup.mem_top _⟩
    · rw [u3_mem_unipotentNatMonoid_iff]; omega
    · simp
  exact le_antisymm hle hge

private def boxList (k : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range k).flatMap fun a ↦
    (List.range k).flatMap fun b ↦
      (List.range k).map fun c ↦ (a, b, c)

private theorem mem_boxList {k : ℕ} {x : ℕ × ℕ × ℕ} :
    x ∈ boxList k ↔ x.1 < k ∧ x.2.1 < k ∧ x.2.2 < k := by
  simp only [boxList, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨fun ⟨a, ha, b, hb, c, hc, h⟩ ↦ h ▸ ⟨ha, hb, hc⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨x.1, h1, x.2.1, h2, x.2.2, h3, rfl⟩⟩

private def inBoxSubBool (k : ℕ) (L : List (ℕ × ℕ × ℕ)) (a b c : ℕ) : Bool :=
  decide (k ≤ a ∨ k ≤ b ∨ k ≤ c) || decide ((a, b, c) ∈ L)

private def submonoidOfBox (k : ℕ) (L : List (ℕ × ℕ × ℕ)) (h0 : (0, 0, 0) ∈ L)
    (hmul : L.all (fun x ↦ L.all (fun y ↦
      inBoxSubBool k L (x.1 + y.1) (x.2.1 + y.2.1 + x.1 * y.2.2) (x.2.2 + y.2.2))) = true) :
    Submonoid (upperUnitriangularGroup (Fin 3) ℤ) where
  carrier := {A | A ∈ unipotentNatMonoid 3 ∧
    (k ≤ (entry A 0 1).toNat ∨ k ≤ (entry A 0 2).toNat ∨ k ≤ (entry A 1 2).toNat ∨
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
    · rcases hB' with ha | hb | hc | h2
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · have hres := List.all_eq_true.mp (List.all_eq_true.mp hmul _ h1) _ h2
        simp only [inBoxSubBool, Bool.or_eq_true, decide_eq_true_eq] at hres; tauto

private theorem submonoidOfBox_le_unipotentNatMonoid {k : ℕ} {L : List (ℕ × ℕ × ℕ)} {h0 hmul} :
    submonoidOfBox k L h0 hmul ≤ unipotentNatMonoid 3 := fun _ h ↦ h.1

private theorem u3_nat_mem_submonoidOfBox_iff {k : ℕ} {L : List (ℕ × ℕ × ℕ)} {h0 hmul}
    (a b c : ℕ) :
    u3 a b c ∈ submonoidOfBox k L h0 hmul ↔ inBoxSubBool k L a b c = true := by
  change (u3 a b c ∈ unipotentNatMonoid 3 ∧ _) ↔ _
  rw [u3_mem_unipotentNatMonoid_iff]
  simp only [entry_u3_01, entry_u3_02, entry_u3_12, Int.toNat_natCast, inBoxSubBool,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h; rcases h.2 with h1 | h1 | h1 | h1 <;> tauto
  · intro h
    refine ⟨⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩, ?_⟩
    rcases h with (h1 | h1 | h1) | h1 <;> tauto

private theorem fundamentalMonoid_le_submonoidOfBox {k : ℕ} (hk : 2 ≤ k)
    {L : List (ℕ × ℕ × ℕ)} {h0 hmul} :
    fundamentalMonoid 3 k ≤ submonoidOfBox k L h0 hmul := by
  intro A hA
  rcases exists_nat_u3 (fundamentalMonoid_le_unipotentNatMonoid 3 k hA) with ⟨a, b, c, rfl⟩
  rw [u3_mem_fundamentalMonoid_iff hk] at hA
  rw [u3_nat_mem_submonoidOfBox_iff, inBoxSubBool, Bool.or_eq_true, decide_eq_true_eq,
    decide_eq_true_eq]
  rcases hA.2 with ⟨ha, hb, hc⟩ | h | h | h
  · right
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    have hc0 : c = 0 := by omega
    subst ha0 hb0 hc0
    exact h0
  · left; left; omega
  · left; right; left; omega
  · left; right; right; omega

private def frobBoxBool (k : ℕ) (L W : List (ℕ × ℕ × ℕ)) (isLeft : Bool)
    (t : ℕ × ℕ × ℕ) : Bool :=
  !decide (t ∈ L) && W.all fun x ↦ decide (x = (0, 0, 0)) ||
    if isLeft then inBoxSubBool k L (t.1 + x.1) (t.2.1 + x.2.1 + t.1 * x.2.2) (t.2.2 + x.2.2)
    else inBoxSubBool k L (x.1 + t.1) (x.2.1 + t.2.1 + x.1 * t.2.2) (x.2.2 + t.2.2)

private theorem mem_frob_submonoidOfBox_aux {k : ℕ} {L : List (ℕ × ℕ × ℕ)} {h0 hmul}
    (I : Set (upperUnitriangularGroup (Fin 3) ℤ)) (hI_sub : I ⊆ unipotentNatMonoid 3)
    (W : List (ℕ × ℕ × ℕ))
    (hW : ∀ x y z : ℕ, x < k → y < k → z < k → u3 x y z ∈ I → (x, y, z) ∈ W)
    (hW_mem : ∀ w ∈ W, u3 w.1 w.2.1 w.2.2 ∈ I)
    (isLeft : Bool) {A : upperUnitriangularGroup (Fin 3) ℤ} :
    (A ∈ unipotentNatMonoid 3 ∧ A ∉ submonoidOfBox k L h0 hmul ∧
      ∀ X ∈ starSet I, (if isLeft then A * X else X * A) ∈ submonoidOfBox k L h0 hmul) ↔
    ∃ a b c : ℕ, a < k ∧ b < k ∧ c < k ∧ A = u3 a b c ∧
      frobBoxBool k L W isLeft (a, b, c) = true := by
  constructor
  · rintro ⟨hAU, hnotS, hmulF⟩
    rcases exists_nat_u3 hAU with ⟨a, b, c, rfl⟩
    rw [u3_nat_mem_submonoidOfBox_iff, inBoxSubBool, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq] at hnotS
    push Not at hnotS
    refine ⟨a, b, c, hnotS.1.1, hnotS.1.2.1, hnotS.1.2.2, rfl, ?_⟩
    simp only [frobBoxBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨hnotS.2, fun ⟨x₁, x₂, x₃⟩ hx ↦ ?_⟩
    by_cases hx0 : (x₁, x₂, x₃) = (0, 0, 0)
    · exact Or.inl hx0
    · right
      have hXstar : u3 x₁ x₂ x₃ ∈ starSet I := by
        refine mem_starSet.mpr ⟨hW_mem _ hx, fun h1 ↦ ?_⟩
        rw [← u3_one, u3_inj] at h1
        have h1' : x₁ = 0 := by omega
        have h2' : x₂ = 0 := by omega
        have h3' : x₃ = 0 := by omega
        subst h1' h2' h3'
        exact hx0 rfl
      have hmem := hmulF _ hXstar
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢
        rw [u3_nat_mul, u3_nat_mem_submonoidOfBox_iff] at hmem; exact hmem
      · simp only [↓reduceIte] at hmem ⊢
        rw [u3_nat_mul, u3_nat_mem_submonoidOfBox_iff] at hmem; exact hmem
  · rintro ⟨a, b, c, ha, hb, hc, rfl, hfb⟩
    simp only [frobBoxBool, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hfb
    refine ⟨(u3_mem_unipotentNatMonoid_iff _ _ _).mpr
      ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩, ?_, ?_⟩
    · rw [u3_nat_mem_submonoidOfBox_iff, inBoxSubBool, Bool.or_eq_true,
        decide_eq_true_eq, decide_eq_true_eq]
      rintro ((h | h | h) | h) <;> [omega; omega; omega; exact hfb.1 h]
    · intro X hX
      rcases mem_starSet.mp hX with ⟨hXI, hX1⟩
      rcases exists_nat_u3 (hI_sub hXI) with ⟨x, y, z, rfl⟩
      by_cases hbig : k ≤ x ∨ k ≤ y ∨ k ≤ z
      · have hbig_box : ∀ u v w : ℕ, k ≤ u ∨ k ≤ v ∨ k ≤ w →
            u3 u v w ∈ submonoidOfBox k L h0 hmul := fun u v w huvw ↦ by
          rw [u3_nat_mem_submonoidOfBox_iff, inBoxSubBool, Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inl huvw
        cases isLeft
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [u3_nat_mul]; apply hbig_box; rcases hbig with h | h | h <;> omega
        · simp only [↓reduceIte]
          rw [u3_nat_mul]; apply hbig_box; rcases hbig with h | h | h <;> omega
      · push Not at hbig
        have hres := hfb.2 (x, y, z) (hW x y z hbig.1 hbig.2.1 hbig.2.2 hXI)
        rcases hres with h0eq | hok
        · exfalso; apply hX1
          rcases h0eq with ⟨rfl, rfl, rfl⟩; exact u3_one
        · cases isLeft
          · simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
            rw [u3_nat_mul, u3_nat_mem_submonoidOfBox_iff]; exact hok
          · simp only [↓reduceIte] at hok ⊢
            rw [u3_nat_mul, u3_nat_mem_submonoidOfBox_iff]; exact hok

private theorem mem_rightFrobenius_submonoidOfBox_iff {k : ℕ}
    {L : List (ℕ × ℕ × ℕ)} {h0 hmul} (A : upperUnitriangularGroup (Fin 3) ℤ) :
    A ∈ rightFrobenius ⊤ (submonoidOfBox k L h0 hmul : Set _) ↔
      ∃ a b c : ℕ, a < k ∧ b < k ∧ c < k ∧ A = u3 a b c ∧
        frobBoxBool k L (boxList k) false (a, b, c) = true := by
  have h := mem_frob_submonoidOfBox_aux (k := k) (L := L) (h0 := h0) (hmul := hmul)
    (unipotentNatMonoid 3 : Set _) (fun _ h ↦ h) (boxList k)
    (fun x y z hx hy hz _ ↦ mem_boxList.mpr ⟨hx, hy, hz⟩)
    (fun w _ ↦ SetLike.mem_coe.mpr ((u3_mem_unipotentNatMonoid_iff _ _ _).mpr
      ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩)) false (A := A)
  simpa only [mem_rightFrobenius, natPoints_top, SetLike.mem_coe, Bool.false_eq_true, ↓reduceIte]
    using h

private theorem mem_leftFrobenius_submonoidOfBox_iff {k : ℕ}
    {L : List (ℕ × ℕ × ℕ)} {h0 hmul} (A : upperUnitriangularGroup (Fin 3) ℤ) :
    A ∈ leftFrobenius ⊤ (submonoidOfBox k L h0 hmul : Set _) ↔
      ∃ a b c : ℕ, a < k ∧ b < k ∧ c < k ∧ A = u3 a b c ∧
        frobBoxBool k L (boxList k) true (a, b, c) = true := by
  have h := mem_frob_submonoidOfBox_aux (k := k) (L := L) (h0 := h0) (hmul := hmul)
    (unipotentNatMonoid 3 : Set _) (fun _ h ↦ h) (boxList k)
    (fun x y z hx hy hz _ ↦ mem_boxList.mpr ⟨hx, hy, hz⟩)
    (fun w _ ↦ SetLike.mem_coe.mpr ((u3_mem_unipotentNatMonoid_iff _ _ _).mpr
      ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩)) true (A := A)
  simpa only [mem_leftFrobenius, natPoints_top, SetLike.mem_coe, ↓reduceIte] using h

private theorem frob_image_of_bool {k : ℕ} {P : ℕ × ℕ × ℕ → Bool}
    {S : Set (upperUnitriangularGroup (Fin 3) ℤ)}
    (hS : ∀ A, A ∈ S ↔ ∃ a b c : ℕ, a < k ∧ b < k ∧ c < k ∧ A = u3 a b c ∧ P (a, b, c) = true)
    (R : List (ℕ × ℕ × ℕ))
    (hcheck : (boxList k).all (fun t ↦ P t == decide (t ∈ R)) = true)
    (hR : R.all (fun t ↦ decide (t.1 < k ∧ t.2.1 < k ∧ t.2.2 < k)) = true) :
    S = (fun t : ℕ × ℕ × ℕ ↦ u3 t.1 t.2.1 t.2.2) '' {t | t ∈ R} := by
  ext A
  rw [hS A]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, rfl, hP⟩
    have heq := List.all_eq_true.mp hcheck (a, b, c) (mem_boxList.mpr ⟨ha, hb, hc⟩)
    simp only [beq_iff_eq] at heq
    rw [hP] at heq
    exact ⟨(a, b, c), of_decide_eq_true heq.symm, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have hlt := List.all_eq_true.mp hR t ht
    simp only [decide_eq_true_eq] at hlt
    have heq := List.all_eq_true.mp hcheck t (mem_boxList.mpr hlt)
    simp only [beq_iff_eq] at heq
    exact ⟨t.1, t.2.1, t.2.2, hlt.1, hlt.2.1, hlt.2.2, rfl, heq.trans (decide_eq_true ht)⟩

private theorem mem_pseudoFrob_submonoidOfBox_iff {k : ℕ} {L : List (ℕ × ℕ × ℕ)} {h0 hmul}
    (isLeft : Bool) (A : upperUnitriangularGroup (Fin 3) ℤ) :
    (A ∈ natPoints (⊤ : Subgroup (upperUnitriangularGroup (Fin 3) ℤ)) ∧
      A ∉ (submonoidOfBox k L h0 hmul : Set _) ∧
      ∀ C ∈ starSet (submonoidOfBox k L h0 hmul : Set _),
        (if isLeft then A * C else C * A) ∈ (submonoidOfBox k L h0 hmul : Set _)) ↔
      ∃ a b c : ℕ, a < k ∧ b < k ∧ c < k ∧ A = u3 a b c ∧
        frobBoxBool k L L isLeft (a, b, c) = true := by
  have h := mem_frob_submonoidOfBox_aux (k := k) (L := L) (h0 := h0) (hmul := hmul)
    (submonoidOfBox k L h0 hmul : Set _) submonoidOfBox_le_unipotentNatMonoid L
    (fun x y z hx hy hz hmem ↦ by
      have hmem' := (u3_nat_mem_submonoidOfBox_iff x y z).mp (SetLike.mem_coe.mp hmem)
      simp only [inBoxSubBool, Bool.or_eq_true, decide_eq_true_eq] at hmem'
      rcases hmem' with (h1 | h1 | h1) | h1 <;> [omega; omega; omega; exact h1])
    (fun w hw ↦ SetLike.mem_coe.mpr ((u3_nat_mem_submonoidOfBox_iff _ _ _).mpr (by
      simp only [inBoxSubBool, Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hw)))
    isLeft (A := A)
  simpa only [natPoints_top, SetLike.mem_coe] using h

private theorem mem_rightPseudoFrobenius_submonoidOfBox_iff {k : ℕ}
    {L : List (ℕ × ℕ × ℕ)} {h0 hmul} (A : upperUnitriangularGroup (Fin 3) ℤ) :
    A ∈ rightPseudoFrobenius ⊤ (submonoidOfBox k L h0 hmul)
        (submonoidOfBox k L h0 hmul : Set _) ↔
      ∃ a b c : ℕ, a < k ∧ b < k ∧ c < k ∧ A = u3 a b c ∧
        frobBoxBool k L L false (a, b, c) = true := by
  simpa only [mem_rightPseudoFrobenius, Bool.false_eq_true, ↓reduceIte] using
    mem_pseudoFrob_submonoidOfBox_iff (k := k) (L := L) (h0 := h0) (hmul := hmul) false A

private theorem mem_leftPseudoFrobenius_submonoidOfBox_iff {k : ℕ}
    {L : List (ℕ × ℕ × ℕ)} {h0 hmul} (A : upperUnitriangularGroup (Fin 3) ℤ) :
    A ∈ leftPseudoFrobenius ⊤ (submonoidOfBox k L h0 hmul)
        (submonoidOfBox k L h0 hmul : Set _) ↔
      ∃ a b c : ℕ, a < k ∧ b < k ∧ c < k ∧ A = u3 a b c ∧
        frobBoxBool k L L true (a, b, c) = true := by
  simpa only [mem_leftPseudoFrobenius, ↓reduceIte] using
    mem_pseudoFrob_submonoidOfBox_iff (k := k) (L := L) (h0 := h0) (hmul := hmul) true A

private def gapBoxBool (L : List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ) : Bool := !decide (t ∈ L)

private theorem gaps_submonoidOfBox_iff {k : ℕ} {L : List (ℕ × ℕ × ℕ)} {h0 hmul}
    (A : upperUnitriangularGroup (Fin 3) ℤ) :
    A ∈ gaps ⊤ (submonoidOfBox k L h0 hmul) ↔
      ∃ a b c : ℕ, a < k ∧ b < k ∧ c < k ∧ A = u3 a b c ∧ gapBoxBool L (a, b, c) = true := by
  rw [mem_gaps, natPoints_top]
  constructor
  · rintro ⟨hAU, hnotS⟩
    rcases exists_nat_u3 hAU with ⟨a, b, c, rfl⟩
    rw [u3_nat_mem_submonoidOfBox_iff, inBoxSubBool, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq] at hnotS
    push Not at hnotS
    exact ⟨a, b, c, hnotS.1.1, hnotS.1.2.1, hnotS.1.2.2, rfl, by simp [gapBoxBool, hnotS.2]⟩
  · rintro ⟨a, b, c, ha, hb, hc, rfl, hnotL⟩
    simp only [gapBoxBool, Bool.not_eq_true', decide_eq_false_iff_not] at hnotL
    refine ⟨(u3_mem_unipotentNatMonoid_iff _ _ _).mpr
      ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩, ?_⟩
    rw [u3_nat_mem_submonoidOfBox_iff, inBoxSubBool, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    rintro ((h | h | h) | h) <;> [omega; omega; omega; exact hnotL h]

private theorem ncard_image_u3_of_nodup {L : List (ℕ × ℕ × ℕ)} (hnodup : L.Nodup) :
    ((fun t : ℕ × ℕ × ℕ ↦ u3 t.1 t.2.1 t.2.2) '' {t | t ∈ L}).ncard = L.length := by
  have hinj : Function.Injective (fun t : ℕ × ℕ × ℕ ↦ u3 t.1 t.2.1 t.2.2) := by
    intro x y h; rw [u3_inj] at h
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  have hset : {t : ℕ × ℕ × ℕ | t ∈ L} = (L.toFinset : Set (ℕ × ℕ × ℕ)) := by ext t; simp
  rw [Set.ncard_image_of_injective _ hinj, hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hnodup]

/-! ### Examples `E1:SandS^*` and `E2:fundamental` -/

/-- Example `E1:SandS^*`: for any unipotent numerical monoid `S`, `S` is a right ideal of `S` and
`S* = S \ {1}` is a proper right ideal of `S`. -/
theorem example_E1_self_and_star {n : ℕ}
    {G : Subgroup (upperUnitriangularGroup (Fin n) ℤ)}
    {S : Submonoid (upperUnitriangularGroup (Fin n) ℤ)}
    (hS : IsUnipotentNumericalMonoid G S) :
    IsRightIdeal (selfRightIdeal hS.le_natPoints) ∧
      IsProperRightIdeal (starRightIdeal hS.le_natPoints) := by
  rw [isRightIdeal_iff, isProperRightIdeal_iff, coe_selfRightIdeal, coe_starRightIdeal]
  refine ⟨Set.Subset.rfl, starSet_subset _, fun hEq ↦ ?_⟩
  have h1 : (1 : upperUnitriangularGroup (Fin n) ℤ) ∈ starSet (S : Set _) := by
    rw [hEq]; exact SetLike.mem_coe.mpr S.one_mem
  exact (mem_starSet.mp h1).2 rfl

/-- `P(n, ℕ)` is a unipotent numerical monoid in `P(n, ℤ)`. -/
theorem isUnipotentNumericalMonoid_natPoints_parabolic (n : ℕ) :
    IsUnipotentNumericalMonoid (parabolicSubgroup n) (natPoints (parabolicSubgroup n)) :=
  ⟨le_rfl, by simp, fg_natPoints_parabolicSubgroup n⟩

/-- Concrete `P(3, ℕ)` witness for Example `E1:SandS^*`. -/
theorem example_E1_parabolic_witness :
    let hS := isUnipotentNumericalMonoid_natPoints_parabolic 3
    IsRightIdeal (selfRightIdeal hS.le_natPoints) ∧
      IsProperRightIdeal (starRightIdeal hS.le_natPoints) ∧
      (1 : upperUnitriangularGroup (Fin 3) ℤ) ∈ selfRightIdeal hS.le_natPoints ∧
      (1 : upperUnitriangularGroup (Fin 3) ℤ) ∉ starRightIdeal hS.le_natPoints := by
  intro hS
  refine ⟨(example_E1_self_and_star hS).1, (example_E1_self_and_star hS).2, ?_, ?_⟩
  · rw [← SetLike.mem_coe, coe_selfRightIdeal]
    exact (natPoints (parabolicSubgroup 3)).one_mem
  · rw [← SetLike.mem_coe, coe_starRightIdeal, mem_starSet]
    exact fun h ↦ h.2 rfl

/-- Example `E2:fundamental` (repaired for `U(n, ℕ)_k*`): in `U(3, ℕ)`, `S = U(3, ℕ)_2` is a
unipotent numerical monoid with generating number `r(S) = 2`, and `U(3, ℕ)_2*` is a two-sided
ideal of `S`. Note that `U(n, ℕ)_k` without puncturing fails to be an ideal for `k ≥ 2` in
general (disproved in `Errata.lean`). -/
theorem example_E2_fundamental_star :
    IsUnipotentNumericalMonoid ⊤ (fundamentalMonoid 3 2) ∧
      generatingNumber ⊤ (fundamentalMonoid 3 2) = 2 ∧
      ∃ I : RelTwoSidedIdeal ⊤ (fundamentalMonoid 3 2),
        (I : Set (upperUnitriangularGroup (Fin 3) ℤ)) =
          starSet (fundamentalMonoid 3 2 : Set _) ∧ IsIdeal I := by
  have hS : IsUnipotentNumericalMonoid ⊤ (fundamentalMonoid 3 2) :=
    isUnipotentNumericalMonoid_top_of_fundamental_le
      (fundamentalMonoid_le_unipotentNatMonoid 3 2) le_rfl
  have hr : generatingNumber ⊤ (fundamentalMonoid 3 2) = 2 := by
    refine generatingNumber_eq_of_fundamental_le hS le_rfl le_rfl ?_
    rw [u3_mem_fundamentalMonoid_iff (by decide)]
    simp
  exact ⟨hS, hr, fundamentalMonoid_star_ideal hS hr.le⟩

/-! ### Example `F:necessary` -/

private noncomputable def parabolicSdiff (E : Set (upperUnitriangularGroup (Fin 3) ℤ))
    (h1 : (1 : upperUnitriangularGroup (Fin 3) ℤ) ∉ E)
    (hmul : ∀ a₁ b₁ a₂ b₂ : ℕ, p3 a₁ b₁ ∉ E → p3 a₂ b₂ ∉ E →
      p3 (a₁ + a₂ : ℕ) (b₁ + b₂ : ℕ) ∉ E) :
    Submonoid (upperUnitriangularGroup (Fin 3) ℤ) where
  carrier := (natPoints (parabolicSubgroup 3) : Set (upperUnitriangularGroup (Fin 3) ℤ)) \ E
  one_mem' := ⟨(natPoints _).one_mem, h1⟩
  mul_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨mul_mem hA hB, ?_⟩
    rcases exists_nat_p3 hA with ⟨a₁, b₁, rfl⟩
    rcases exists_nat_p3 hB with ⟨a₂, b₂, rfl⟩
    rw [p3_mul, ← Int.natCast_add, ← Int.natCast_add]
    exact hmul a₁ b₁ a₂ b₂ hA' hB'

/-- The reducible monoid `S_Fnec = P(3, ℕ) \ {p3 0 1, p3 0 3, p3 1 0, p3 3 0}` in `P(3, ℕ)`. -/
noncomputable def S_Fnec : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) :=
  parabolicSdiff {p3 0 1, p3 0 3, p3 1 0, p3 3 0}
    (by simp [← p3_one])
    (fun a₁ b₁ a₂ b₂ h1 h2 ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, p3_inj] at h1 h2 ⊢; omega)

/-- Overmonoid `S₁ = P(3, ℕ) \ {p3 0 1, p3 0 3}` of `S_Fnec`. -/
noncomputable def S_Fnec1 : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) :=
  parabolicSdiff {p3 0 1, p3 0 3}
    (by simp [← p3_one])
    (fun a₁ b₁ a₂ b₂ h1 h2 ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, p3_inj] at h1 h2 ⊢; omega)

/-- Overmonoid `S₂ = P(3, ℕ) \ {p3 1 0, p3 3 0}` of `S_Fnec`. -/
noncomputable def S_Fnec2 : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) :=
  parabolicSdiff {p3 1 0, p3 3 0}
    (by simp [← p3_one])
    (fun a₁ b₁ a₂ b₂ h1 h2 ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, p3_inj] at h1 h2 ⊢; omega)

@[simp]
theorem mem_S_Fnec {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ S_Fnec ↔
      A ∈ natPoints (parabolicSubgroup 3) ∧ A ∉ ({p3 0 1, p3 0 3, p3 1 0, p3 3 0} : Set _) :=
  Iff.rfl

@[simp]
theorem mem_S_Fnec1 {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ S_Fnec1 ↔ A ∈ natPoints (parabolicSubgroup 3) ∧ A ∉ ({p3 0 1, p3 0 3} : Set _) :=
  Iff.rfl

@[simp]
theorem mem_S_Fnec2 {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ S_Fnec2 ↔ A ∈ natPoints (parabolicSubgroup 3) ∧ A ∉ ({p3 1 0, p3 3 0} : Set _) :=
  Iff.rfl

private theorem unm_parabolicSdiff {E : Set (upperUnitriangularGroup (Fin 3) ℤ)}
    (hE : E.Finite) {h1 hmul} :
    IsUnipotentNumericalMonoid (parabolicSubgroup 3) (parabolicSdiff E h1 hmul) :=
  isUnipotentNumericalMonoid_parabolic_of_finite_gaps (fun _ h ↦ h.1)
    (hE.subset fun _ hA ↦ by by_contra hnot; exact hA.2 ⟨hA.1, hnot⟩)

/-- Example `F:necessary`: `S_Fnec` is a reducible commutative unipotent numerical monoid with
`F_t(S_Fnec) = {p3 0 3, p3 3 0}` intersecting `A * S_Fnec` for every gap `A`. -/
theorem example_F_necessary :
    IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_Fnec ∧
      twoSidedFrobenius (parabolicSubgroup 3) (S_Fnec : Set _) = {p3 0 3, p3 3 0} ∧
      (∀ A ∈ gaps (parabolicSubgroup 3) S_Fnec,
        (twoSidedFrobenius (parabolicSubgroup 3) (S_Fnec : Set _) ∩
          ({A} * (S_Fnec : Set _))).Nonempty) ∧
      (S_Fnec = S_Fnec1 ⊓ S_Fnec2 ∧ S_Fnec < S_Fnec1 ∧ S_Fnec < S_Fnec2 ∧
        IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_Fnec1 ∧
        IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_Fnec2) ∧
      ¬ IsIrreducible (parabolicSubgroup 3) S_Fnec := by
  have hS : IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_Fnec :=
    unm_parabolicSdiff (Set.toFinite _)
  have hS1 : IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_Fnec1 :=
    unm_parabolicSdiff (Set.toFinite _)
  have hS2 : IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_Fnec2 :=
    unm_parabolicSdiff (Set.toFinite _)
  have hFt : twoSidedFrobenius (parabolicSubgroup 3) (S_Fnec : Set _) = {p3 0 3, p3 3 0} := by
    have hcomm : ∀ A ∈ S_Fnec, ∀ B ∈ S_Fnec, A * B = B * A := fun A hA B hB ↦
      parabolicSubgroup_comm (mem_natPoints.mp hA.1).1 (mem_natPoints.mp hB.1).1
    rw [twoSidedFrobenius_eq_leftFrobenius_of_comm hS hcomm]
    ext A
    simp only [mem_leftFrobenius, SetLike.mem_coe, mem_S_Fnec, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hAN, hnot, hL⟩
      have hmem : A ∈ ({p3 0 1, p3 0 3, p3 1 0, p3 3 0} : Set _) := by
        by_contra h; exact hnot ⟨hAN, h⟩
      rcases hmem with rfl | rfl | rfl | rfl
      · exfalso
        have hp02 : p3 0 2 ∈ starSet (natPoints (parabolicSubgroup 3) : Set _) :=
          mem_starSet.mpr ⟨(p3_mem_natPoints_parabolic 0 2).mpr (by omega),
            by rw [← p3_one, ne_eq, p3_inj]; omega⟩
        have hbad := hL (p3 0 2) hp02
        rw [p3_mul] at hbad; exact hbad.2 (Or.inr (Or.inl (by simp)))
      · exact Or.inl rfl
      · exfalso
        have hp20 : p3 2 0 ∈ starSet (natPoints (parabolicSubgroup 3) : Set _) :=
          mem_starSet.mpr ⟨(p3_mem_natPoints_parabolic 2 0).mpr (by omega),
            by rw [← p3_one, ne_eq, p3_inj]; omega⟩
        have hbad := hL (p3 2 0) hp20
        rw [p3_mul] at hbad; exact hbad.2 (Or.inr (Or.inr (Or.inr (by simp))))
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;>
        refine ⟨(p3_mem_natPoints_parabolic _ _).mpr (by omega), fun h ↦ h.2 (by simp),
          fun X hX ↦ ?_⟩ <;>
        rcases mem_starSet.mp hX with ⟨hXN, hX1⟩ <;>
        rcases exists_nat_p3 hXN with ⟨x, y, rfl⟩ <;>
        rw [← p3_one, ne_eq, p3_inj] at hX1 <;>
        rw [p3_mul] <;>
        refine ⟨(p3_mem_natPoints_parabolic _ _).mpr (by omega), fun h ↦ ?_⟩ <;>
        rcases h with h | h | h | h <;> rw [p3_inj] at h <;> omega
  have hhit : ∀ A ∈ gaps (parabolicSubgroup 3) S_Fnec,
      (twoSidedFrobenius (parabolicSubgroup 3) (S_Fnec : Set _) ∩
        ({A} * (S_Fnec : Set _))).Nonempty := by
    intro A hA
    rcases mem_gaps.mp hA with ⟨hAN, hnot⟩
    have hmem : A ∈ ({p3 0 1, p3 0 3, p3 1 0, p3 3 0} : Set _) := by
      by_contra h; exact hnot ⟨hAN, h⟩
    rw [hFt]
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨p3 0 3, Or.inl rfl, p3 0 1, rfl, p3 0 2,
        ⟨(p3_mem_natPoints_parabolic 0 2).mpr (by omega), by simp [p3_inj]⟩, by simp⟩
    · exact ⟨p3 0 3, Or.inl rfl, p3 0 3, rfl, 1, S_Fnec.one_mem, mul_one _⟩
    · exact ⟨p3 3 0, Or.inr rfl, p3 1 0, rfl, p3 2 0,
        ⟨(p3_mem_natPoints_parabolic 2 0).mpr (by omega), by simp [p3_inj]⟩, by simp⟩
    · exact ⟨p3 3 0, Or.inr rfl, p3 3 0, rfl, 1, S_Fnec.one_mem, mul_one _⟩
  have hinf : S_Fnec = S_Fnec1 ⊓ S_Fnec2 := by
    ext A
    simp only [Submonoid.mem_inf, mem_S_Fnec, mem_S_Fnec1, mem_S_Fnec2, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  have hlt1 : S_Fnec < S_Fnec1 := lt_of_le_of_ne (hinf ▸ inf_le_left) fun hEq ↦ by
    have h10 : p3 1 0 ∈ S_Fnec1 :=
      ⟨(p3_mem_natPoints_parabolic 1 0).mpr (by omega), by simp [p3_inj]⟩
    rw [← hEq, mem_S_Fnec] at h10; exact h10.2 (by simp)
  have hlt2 : S_Fnec < S_Fnec2 := lt_of_le_of_ne (hinf ▸ inf_le_right) fun hEq ↦ by
    have h01 : p3 0 1 ∈ S_Fnec2 :=
      ⟨(p3_mem_natPoints_parabolic 0 1).mpr (by omega), by simp [p3_inj]⟩
    rw [← hEq, mem_S_Fnec] at h01; exact h01.2 (by simp)
  exact ⟨hS, hFt, hhit, ⟨hinf, hlt1, hlt2, hS1, hS2⟩, fun hIrr ↦
    ((isIrreducible_def _ _).mp hIrr).2 S_Fnec1 S_Fnec2 hS1 hS2 hlt1 hlt2 hinf.symm⟩

/-! ### Example `F:2nd` and `F:Hasse` -/

private theorem mem_natPoints_of_parabolicFundamental {k : ℕ}
    {A : upperUnitriangularGroup (Fin 3) ℤ} (hA : A ∈ parabolicFundamentalMonoid 3 k) :
    A ∈ natPoints (parabolicSubgroup 3) :=
  mem_natPoints.mpr ⟨(mem_parabolicFundamentalMonoid.mp hA).2,
    fundamentalMonoid_le_unipotentNatMonoid 3 k (mem_parabolicFundamentalMonoid.mp hA).1⟩

private theorem p3_mem_parabolic_cases {A : upperUnitriangularGroup (Fin 3) ℤ}
    (hA : A ∈ natPoints (parabolicSubgroup 3)) :
    A ∈ parabolicFundamentalMonoid 3 2 ∨ A = p3 1 0 ∨ A = p3 0 1 ∨ A = p3 1 1 := by
  rcases exists_nat_p3 hA with ⟨a, b, rfl⟩
  by_cases hbig : 2 ≤ a ∨ 2 ≤ b
  · left; rw [p3_mem_parabolicFundamentalMonoid_iff (by decide)]
    exact ⟨⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩, Or.inr (by omega)⟩
  · have ha : a ≤ 1 := by omega
    have hb : b ≤ 1 := by omega
    interval_cases a <;> interval_cases b
    · left; rw [p3_mem_parabolicFundamentalMonoid_iff (by decide)]; simp
    · right; right; left; rfl
    · right; left; rfl
    · right; right; right; rfl

private noncomputable def mkParabolicTorsion (U : Set (upperUnitriangularGroup (Fin 3) ℤ))
    (hU : U ⊆ {p3 1 0, p3 0 1, p3 1 1}) :
    TorsionIdeal (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) :=
  let hright : ∀ A ∈ (parabolicFundamentalMonoid 3 2 : Set _) ∪ U,
      ∀ B ∈ parabolicFundamentalMonoid 3 2,
        A * B ∈ (parabolicFundamentalMonoid 3 2 : Set _) ∪ U := by
    rintro A (hA | hA) B hB
    · exact Or.inl ((parabolicFundamentalMonoid 3 2).mul_mem hA hB)
    · by_cases hB1 : B = 1
      · subst hB1; simpa using Or.inr hA
      · left
        rcases exists_nat_p3 (mem_natPoints_of_parabolicFundamental hB) with ⟨b₁, b₂, rfl⟩
        rw [p3_mem_parabolicFundamentalMonoid_iff (by decide)] at hB
        rw [← p3_one] at hB1
        rw [p3_inj] at hB1
        have hb_ge : 2 ≤ b₁ ∨ 2 ≤ b₂ := by omega
        rcases hU hA with rfl | rfl | rfl <;>
          (rw [SetLike.mem_coe, p3_mul, p3_mem_parabolicFundamentalMonoid_iff (by decide)];
           exact ⟨⟨by omega, by omega⟩, Or.inr (by omega)⟩)
  { val :=
      { carrier := (parabolicFundamentalMonoid 3 2 : Set _) ∪ U
        subset_natPoints' := by
          rintro A (hA | hA)
          · exact mem_natPoints_of_parabolicFundamental hA
          · rcases hU hA with rfl | rfl | rfl <;>
              rw [SetLike.mem_coe, p3_mem_natPoints_parabolic] <;> omega
        mul_right_mem' := fun _ _ hA hB ↦ hright _ hA _ hB
        mul_left_mem' := by
          rintro A B hA hB
          have hBP : B ∈ parabolicSubgroup 3 := by
            rcases hB with hBS | hBU
            · exact (mem_parabolicFundamentalMonoid.mp hBS).2
            · rcases hU hBU with rfl | rfl | rfl <;> exact p3_mem_parabolicSubgroup _ _
          rw [parabolicSubgroup_comm (mem_parabolicFundamentalMonoid.mp hA).2 hBP]
          exact hright B hB A hA }
    subset_val := Set.subset_union_left }

private noncomputable def mkParabolicIdempotent (U : Set (upperUnitriangularGroup (Fin 3) ℤ))
    (hU : U ⊆ {p3 1 0, p3 0 1, p3 1 1})
    (h11 : p3 1 0 ∈ U → p3 0 1 ∈ U → p3 1 1 ∈ U) :
    IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) where
  val := mkParabolicTorsion U hU
  isIdempotent := by
    change (mkParabolicTorsion U hU).val * (mkParabolicTorsion U hU).val =
      (mkParabolicTorsion U hU).val
    ext A
    rw [RelTwoSidedIdeal.mem_mul]
    constructor
    · rintro ⟨X, hX, Y, hY, rfl⟩
      rcases hX with hXS | hXU
      · exact (mkParabolicTorsion U hU).val.mul_left_mem hXS hY
      · rcases hY with hYS | hYU
        · exact (mkParabolicTorsion U hU).val.mul_right_mem (Or.inr hXU) hYS
        · rcases hU hXU with rfl | rfl | rfl <;> rcases hU hYU with rfl | rfl | rfl
          all_goals first
            | exact Or.inl (by
                rw [SetLike.mem_coe, p3_mul, p3_mem_parabolicFundamentalMonoid_iff (by decide)]
                exact ⟨⟨by omega, by omega⟩, Or.inr (by omega)⟩)
            | exact Or.inr (by rw [p3_mul]; exact h11 ‹_› ‹_›)
    · intro hA
      exact ⟨A, hA, 1, Or.inl (parabolicFundamentalMonoid 3 2).one_mem, mul_one A⟩

/-- Torsion ideal `T₀ = P(3, ℕ)_2` in `E(Rel_T(P(3, ℕ)_2, ⊆))`. -/
noncomputable def hasseT₀ :
    IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) :=
  mkParabolicIdempotent ∅ (Set.empty_subset _) (fun h _ ↦ False.elim h)

/-- Torsion ideal `T₁ = P(3, ℕ)_2 ∪ {p3 1 0}` in `E(Rel_T(P(3, ℕ)_2, ⊆))`. -/
noncomputable def hasseT₁ :
    IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) :=
  mkParabolicIdempotent {p3 1 0} (fun _ h ↦ Or.inl h) (fun _ h ↦ by simp [p3_inj] at h)

/-- Torsion ideal `T₂ = P(3, ℕ)_2 ∪ {p3 1 1}` in `E(Rel_T(P(3, ℕ)_2, ⊆))`. -/
noncomputable def hasseT₂ :
    IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) :=
  mkParabolicIdempotent {p3 1 1} (fun _ h ↦ Or.inr (Or.inr h)) (fun h _ ↦ by simp [p3_inj] at h)

/-- Torsion ideal `T₃ = P(3, ℕ)_2 ∪ {p3 0 1}` in `E(Rel_T(P(3, ℕ)_2, ⊆))`. -/
noncomputable def hasseT₃ :
    IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) :=
  mkParabolicIdempotent {p3 0 1} (fun _ h ↦ Or.inr (Or.inl h)) (fun h _ ↦ by simp [p3_inj] at h)

/-- Torsion ideal `T₄ = P(3, ℕ)_2 ∪ {p3 1 0, p3 1 1}` in `E(Rel_T(P(3, ℕ)_2, ⊆))`. -/
noncomputable def hasseT₄ :
    IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) :=
  mkParabolicIdempotent {p3 1 0, p3 1 1} (by rintro _ (rfl | rfl) <;> simp)
    (fun _ h ↦ by simp [p3_inj] at h)

/-- Torsion ideal `T₅ = P(3, ℕ)_2 ∪ {p3 0 1, p3 1 1}` in `E(Rel_T(P(3, ℕ)_2, ⊆))`. -/
noncomputable def hasseT₅ :
    IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) :=
  mkParabolicIdempotent {p3 0 1, p3 1 1} (by rintro _ (rfl | rfl) <;> simp)
    (fun h _ ↦ by simp [p3_inj] at h)

/-- Torsion ideal `T₆ = P(3, ℕ)` in `E(Rel_T(P(3, ℕ)_2, ⊆))`. -/
noncomputable def hasseT₆ :
    IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) :=
  mkParabolicIdempotent {p3 1 0, p3 0 1, p3 1 1} Set.Subset.rfl (fun _ _ ↦ by simp)

/-- The non-idempotent torsion ideal `I_right = P(3, ℕ)_2 ∪ {p3 1 0, p3 0 1}` of `P(3, ℕ)_2`. -/
noncomputable def hasseI_right :
    TorsionIdeal (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) :=
  mkParabolicTorsion {p3 1 0, p3 0 1} (by rintro _ (rfl | rfl) <;> simp)

@[simp]
theorem mem_hasseT₀ {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ hasseT₀ ↔ A ∈ parabolicFundamentalMonoid 3 2 := by
  change A ∈ (parabolicFundamentalMonoid 3 2 : Set _) ∪ ∅ ↔ _; simp

@[simp]
theorem mem_hasseT₁ {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ hasseT₁ ↔ A ∈ parabolicFundamentalMonoid 3 2 ∨ A = p3 1 0 := Iff.rfl

@[simp]
theorem mem_hasseT₂ {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ hasseT₂ ↔ A ∈ parabolicFundamentalMonoid 3 2 ∨ A = p3 1 1 := Iff.rfl

@[simp]
theorem mem_hasseT₃ {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ hasseT₃ ↔ A ∈ parabolicFundamentalMonoid 3 2 ∨ A = p3 0 1 := Iff.rfl

@[simp]
theorem mem_hasseT₄ {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ hasseT₄ ↔ A ∈ parabolicFundamentalMonoid 3 2 ∨ A = p3 1 0 ∨ A = p3 1 1 := Iff.rfl

@[simp]
theorem mem_hasseT₅ {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ hasseT₅ ↔ A ∈ parabolicFundamentalMonoid 3 2 ∨ A = p3 0 1 ∨ A = p3 1 1 := Iff.rfl

@[simp]
theorem mem_hasseT₆ {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ hasseT₆ ↔ A ∈ natPoints (parabolicSubgroup 3) := by
  change A ∈ (parabolicFundamentalMonoid 3 2 : Set _) ∪ {p3 1 0, p3 0 1, p3 1 1} ↔ _
  refine ⟨?_, fun hA ↦ by
    rcases p3_mem_parabolic_cases hA with h | rfl | rfl | rfl
    · exact Or.inl h
    all_goals simp⟩
  rintro (hA | rfl | rfl | rfl)
  · exact mem_natPoints_of_parabolicFundamental hA
  · exact (p3_mem_natPoints_parabolic 1 0).mpr (by omega)
  · exact (p3_mem_natPoints_parabolic 0 1).mpr (by omega)
  · exact (p3_mem_natPoints_parabolic 1 1).mpr (by omega)

@[simp]
theorem mem_hasseI_right {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ hasseI_right ↔ A ∈ parabolicFundamentalMonoid 3 2 ∨ A = p3 1 0 ∨ A = p3 0 1 := Iff.rfl

/-- Example `F:2nd` & `F:Hasse`: classification of `Rel_T(P(3, ℕ)_2, ⊆)` and
`E(Rel_T(P(3, ℕ)_2, ⊆))`, the unipotent numerical monoid `T₂`, the non-idempotent ideal
`I_right`, and the Hasse diagram. -/
theorem example_F_2nd_hasse :
    Function.Injective ![hasseT₀, hasseT₁, hasseT₂, hasseT₃, hasseT₄, hasseT₅, hasseT₆] ∧
      (∀ I : IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2),
        I = hasseT₀ ∨ I = hasseT₁ ∨ I = hasseT₂ ∨ I = hasseT₃ ∨
          I = hasseT₄ ∨ I = hasseT₅ ∨ I = hasseT₆) ∧
      (∀ I : TorsionIdeal (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2),
        I = hasseT₀.val ∨ I = hasseT₁.val ∨ I = hasseT₂.val ∨ I = hasseT₃.val ∨
          I = hasseT₄.val ∨ I = hasseT₅.val ∨ I = hasseT₆.val ∨ I = hasseI_right) ∧
      (∃ T : Submonoid (upperUnitriangularGroup (Fin 3) ℤ),
        (T : Set _) = (hasseT₂ : Set (upperUnitriangularGroup (Fin 3) ℤ)) ∧
          IsUnipotentNumericalMonoid (parabolicSubgroup 3) T) ∧
      (p3 1 0 ∈ hasseI_right ∧ p3 0 1 ∈ hasseI_right ∧
        p3 1 0 * p3 0 1 = p3 1 1 ∧ p3 1 1 ∉ hasseI_right ∧
        ¬ IsIdempotentElem hasseI_right.val) ∧
      (hasseT₀ < hasseT₁ ∧ hasseT₀ < hasseT₂ ∧ hasseT₀ < hasseT₃ ∧
        hasseT₁ < hasseT₄ ∧ hasseT₂ < hasseT₄ ∧ hasseT₂ < hasseT₅ ∧
        hasseT₃ < hasseT₅ ∧ hasseT₄ < hasseT₆ ∧ hasseT₅ < hasseT₆) := by
  classical
  have hS : IsUnipotentNumericalMonoid (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) :=
    isUnipotentNumericalMonoid_parabolic_of_finite_gaps
      (fun _ h ↦ mem_natPoints_of_parabolicFundamental h)
      ((Set.toFinite {p3 1 0, p3 0 1, p3 1 1}).subset fun A ⟨hAN, hnot⟩ ↦ by
        rcases p3_mem_parabolic_cases hAN with h | rfl | rfl | rfl <;> simp_all)
  have hnot_pfm : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → a < 2 → b < 2 → (a ≠ 0 ∨ b ≠ 0) →
      p3 a b ∉ parabolicFundamentalMonoid 3 2 := fun a b _ _ _ _ _ ↦ by
    rw [p3_mem_parabolicFundamentalMonoid_iff (by decide)]; omega
  have h10_not := hnot_pfm 1 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h01_not := hnot_pfm 0 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h11_not := hnot_pfm 1 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  let v : Fin 7 → IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) :=
    ![hasseT₀, hasseT₁, hasseT₂, hasseT₃, hasseT₄, hasseT₅, hasseT₆]
  let sig : IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2) →
      Bool × Bool × Bool :=
    fun I ↦ (decide (p3 1 0 ∈ I), decide (p3 0 1 ∈ I), decide (p3 1 1 ∈ I))
  let code : Fin 7 → Bool × Bool × Bool :=
    ![(false, false, false), (true, false, false), (false, false, true),
      (false, true, false), (true, false, true), (false, true, true), (true, true, true)]
  have hsig : ∀ i : Fin 7, sig (v i) = code i := by
    intro i
    fin_cases i <;>
      simp [v, sig, code, mem_hasseT₀, mem_hasseT₁, mem_hasseT₂, mem_hasseT₃, mem_hasseT₄,
        mem_hasseT₅, mem_hasseT₆, h10_not, h01_not, h11_not, -mem_natPoints,
        p3_mem_natPoints_parabolic]
  have hinj : Function.Injective v := fun i j hEq ↦ by
    have hc : code i = code j := by rw [← hsig i, ← hsig j, hEq]
    clear hEq
    revert i j hc
    decide
  have hclassT : ∀ I : TorsionIdeal (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2),
      I = hasseT₀.val ∨ I = hasseT₁.val ∨ I = hasseT₂.val ∨ I = hasseT₃.val ∨
        I = hasseT₄.val ∨ I = hasseT₅.val ∨ I = hasseT₆.val ∨ I = hasseI_right := by
    intro I
    have hmem_iff : ∀ {J : TorsionIdeal (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2)},
        (p3 1 0 ∈ I ↔ p3 1 0 ∈ J) → (p3 0 1 ∈ I ↔ p3 0 1 ∈ J) →
        (p3 1 1 ∈ I ↔ p3 1 1 ∈ J) → I = J := by
      intro J h10 h01 h11
      ext A
      refine ⟨fun hAI ↦ ?_, fun hAJ ↦ ?_⟩
      · rcases p3_mem_parabolic_cases (I.val.subset_natPoints hAI) with hS_m | rfl | rfl | rfl
        exacts [J.subset_val hS_m, h10.mp hAI, h01.mp hAI, h11.mp hAI]
      · rcases p3_mem_parabolic_cases (J.val.subset_natPoints hAJ) with hS_m | rfl | rfl | rfl
        exacts [I.subset_val hS_m, h10.mpr hAJ, h01.mpr hAJ, h11.mpr hAJ]
    have hmemT : ∀ (J : IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2))
        (A : upperUnitriangularGroup (Fin 3) ℤ), A ∈ J.val ↔ A ∈ J := fun _ _ ↦ Iff.rfl
    by_cases c10 : p3 1 0 ∈ I <;> by_cases c01 : p3 0 1 ∈ I <;> by_cases c11 : p3 1 1 ∈ I
    · right; right; right; right; right; right; left
      exact hmem_iff (by simp [c10, hmemT, -mem_natPoints, p3_mem_natPoints_parabolic])
        (by simp [c01, hmemT, -mem_natPoints, p3_mem_natPoints_parabolic])
        (by simp [c11, hmemT, -mem_natPoints, p3_mem_natPoints_parabolic])
    · right; right; right; right; right; right; right
      exact hmem_iff (by simp [c10]) (by simp [c01]) (by simp [c11, h11_not])
    · right; right; right; right; left
      exact hmem_iff (by simp [c10, hmemT]) (by simp [c01, hmemT, h01_not]) (by simp [c11, hmemT])
    · right; left
      exact hmem_iff (by simp [c10, hmemT]) (by simp [c01, hmemT, h01_not])
        (by simp [c11, hmemT, h11_not])
    · right; right; right; right; right; left
      exact hmem_iff (by simp [c10, hmemT, h10_not]) (by simp [c01, hmemT]) (by simp [c11, hmemT])
    · right; right; right; left
      exact hmem_iff (by simp [c10, hmemT, h10_not]) (by simp [c01, hmemT])
        (by simp [c11, hmemT, h11_not])
    · right; right; left
      exact hmem_iff (by simp [c10, hmemT, h10_not]) (by simp [c01, hmemT, h01_not])
        (by simp [c11, hmemT])
    · left
      exact hmem_iff (by simp [c10, hmemT, h10_not]) (by simp [c01, hmemT, h01_not])
        (by simp [c11, hmemT, h11_not])
  have hIright : p3 1 0 ∈ hasseI_right ∧ p3 0 1 ∈ hasseI_right ∧
      p3 1 0 * p3 0 1 = p3 1 1 ∧ p3 1 1 ∉ hasseI_right ∧
      ¬ IsIdempotentElem hasseI_right.val := by
    refine ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by simp, by simp [h11_not], fun hidem ↦ ?_⟩
    have hmul : p3 1 0 * p3 0 1 ∈ hasseI_right.val * hasseI_right.val :=
      RelTwoSidedIdeal.mem_mul.mpr ⟨p3 1 0, Or.inr (Or.inl rfl), p3 0 1, Or.inr (Or.inr rfl), rfl⟩
    rw [hidem.eq] at hmul
    have hmem : p3 1 0 * p3 0 1 ∈ hasseI_right := hmul
    rw [p3_mul] at hmem
    simp [h11_not] at hmem
  have hclassI : ∀ I : IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2),
      I = hasseT₀ ∨ I = hasseT₁ ∨ I = hasseT₂ ∨ I = hasseT₃ ∨
        I = hasseT₄ ∨ I = hasseT₅ ∨ I = hasseT₆ := by
    intro I
    have hve : ∀ J : IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2),
        I.val = J.val → I = J := fun J h ↦ by ext A; exact SetLike.ext_iff.mp h A
    rcases hclassT I.val with h | h | h | h | h | h | h | h
    · exact Or.inl (hve _ h)
    · exact Or.inr (Or.inl (hve _ h))
    · exact Or.inr (Or.inr (Or.inl (hve _ h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hve _ h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hve _ h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hve _ h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hve _ h))))))
    · exact absurd (h ▸ I.isIdempotent) hIright.2.2.2.2
  have hT2_unm : ∃ T : Submonoid (upperUnitriangularGroup (Fin 3) ℤ),
      (T : Set _) = (hasseT₂ : Set (upperUnitriangularGroup (Fin 3) ℤ)) ∧
        IsUnipotentNumericalMonoid (parabolicSubgroup 3) T :=
    (isUnipotentNumericalMonoid_iff_isIdempotentElem hS hasseT₂.val).mpr hasseT₂.isIdempotent
  have hlt : ∀ {I J : IdempotentTorsion (parabolicSubgroup 3) (parabolicFundamentalMonoid 3 2)},
      (∀ A ∈ I, A ∈ J) → (∃ A ∈ J, A ∉ I) → I < J := fun hle ⟨A, hAJ, hAI⟩ ↦
    lt_of_le_of_ne hle fun hEq ↦ hAI (hEq ▸ hAJ)
  refine ⟨hinj, hclassI, hclassT, hT2_unm, hIright,
    hlt (fun _ h ↦ Or.inl (mem_hasseT₀.mp h)) ⟨p3 1 0, Or.inr rfl, by simp [h10_not]⟩,
    hlt (fun _ h ↦ Or.inl (mem_hasseT₀.mp h)) ⟨p3 1 1, Or.inr rfl, by simp [h11_not]⟩,
    hlt (fun _ h ↦ Or.inl (mem_hasseT₀.mp h)) ⟨p3 0 1, Or.inr rfl, by simp [h01_not]⟩,
    hlt (fun _ h ↦ by rcases mem_hasseT₁.mp h with h | rfl <;> simp [h])
      ⟨p3 1 1, by simp, by simp [h11_not, p3_inj]⟩,
    hlt (fun _ h ↦ by rcases mem_hasseT₂.mp h with h | rfl <;> simp [h])
      ⟨p3 1 0, by simp, by simp [h10_not, p3_inj]⟩,
    hlt (fun _ h ↦ by rcases mem_hasseT₂.mp h with h | rfl <;> simp [h])
      ⟨p3 0 1, by simp, by simp [h01_not, p3_inj]⟩,
    hlt (fun _ h ↦ by rcases mem_hasseT₃.mp h with h | rfl <;> simp [h])
      ⟨p3 1 1, by simp, by simp [h11_not, p3_inj]⟩,
    hlt (fun _ h ↦ mem_hasseT₆.mpr (hasseT₄.val.val.subset_natPoints h))
      ⟨p3 0 1, by simp [-mem_natPoints, p3_mem_natPoints_parabolic], by simp [h01_not, p3_inj]⟩,
    hlt (fun _ h ↦ mem_hasseT₆.mpr (hasseT₅.val.val.subset_natPoints h))
      ⟨p3 1 0, by simp [-mem_natPoints, p3_mem_natPoints_parabolic], by simp [h10_not, p3_inj]⟩⟩

/-! ### Example `E:subtleexample0` -/

private def listN0 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (1, 1, 1), (1, 2, 1), (1, 2, 2), (2, 0, 1), (2, 0, 2), (2, 1, 1)]

/-- The rank-3 monoid `S_subtle0 = N₀ ∪ U(3, ℕ)_3` from Example `E:subtleexample0`. -/
noncomputable def S_subtle0 : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) :=
  submonoidOfBox 3 listN0 (by decide) (by decide)

theorem u3_nat_mem_S_subtle0_iff (a b c : ℕ) :
    u3 a b c ∈ S_subtle0 ↔ 3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c ∨
      (a, b, c) ∈
        [(0, 0, 0), (1, 1, 1), (1, 2, 1), (1, 2, 2), (2, 0, 1), (2, 0, 2), (2, 1, 1)] := by
  rw [S_subtle0, u3_nat_mem_submonoidOfBox_iff, inBoxSubBool, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  simp only [or_assoc]
  rfl

/-- Example `E:subtleexample0`: `S_subtle0` is a unipotent numerical monoid in `U(3, ℕ)` with
`r(S_subtle0) = 3`, `F_r(S_subtle0) = {u3 0 2 2, u3 1 1 2, u3 2 2 2}`,
`F_l(S_subtle0) = {u3 2 2 0, u3 2 2 1, u3 2 2 2}`, and `F_l(S_subtle0) ≠ F_r(S_subtle0)`. -/
theorem example_E_subtleexample0 :
    IsUnipotentNumericalMonoid ⊤ S_subtle0 ∧
      generatingNumber ⊤ S_subtle0 = 3 ∧
      rightFrobenius ⊤ (S_subtle0 : Set (upperUnitriangularGroup (Fin 3) ℤ)) =
        {u3 0 2 2, u3 1 1 2, u3 2 2 2} ∧
      leftFrobenius ⊤ (S_subtle0 : Set (upperUnitriangularGroup (Fin 3) ℤ)) =
        {u3 2 2 0, u3 2 2 1, u3 2 2 2} ∧
      leftFrobenius ⊤ (S_subtle0 : Set (upperUnitriangularGroup (Fin 3) ℤ)) ≠
        rightFrobenius ⊤ (S_subtle0 : Set (upperUnitriangularGroup (Fin 3) ℤ)) := by
  have hS : IsUnipotentNumericalMonoid ⊤ S_subtle0 :=
    isUnipotentNumericalMonoid_top_of_fundamental_le submonoidOfBox_le_unipotentNatMonoid
      (fundamentalMonoid_le_submonoidOfBox (by decide))
  have hr : generatingNumber ⊤ S_subtle0 = 3 :=
    generatingNumber_eq_of_fundamental_le hS (by decide)
      (fundamentalMonoid_le_submonoidOfBox (by decide)) (fun h ↦ by
        have h' : u3 (2 : ℕ) (0 : ℕ) (0 : ℕ) ∈ S_subtle0 := by simpa using h
        rw [u3_nat_mem_S_subtle0_iff] at h'; revert h'; decide)
  have hFr : rightFrobenius ⊤ (S_subtle0 : Set (upperUnitriangularGroup (Fin 3) ℤ)) =
      {u3 0 2 2, u3 1 1 2, u3 2 2 2} := by
    rw [S_subtle0, frob_image_of_bool mem_rightFrobenius_submonoidOfBox_iff
      [(0, 2, 2), (1, 1, 2), (2, 2, 2)] (by decide) (by decide)]
    ext A; simp [eq_comm]
  have hFl : leftFrobenius ⊤ (S_subtle0 : Set (upperUnitriangularGroup (Fin 3) ℤ)) =
      {u3 2 2 0, u3 2 2 1, u3 2 2 2} := by
    rw [S_subtle0, frob_image_of_bool mem_leftFrobenius_submonoidOfBox_iff
      [(2, 2, 0), (2, 2, 1), (2, 2, 2)] (by decide) (by decide)]
    ext A; simp [eq_comm]
  have hne : leftFrobenius ⊤ (S_subtle0 : Set (upperUnitriangularGroup (Fin 3) ℤ)) ≠
      rightFrobenius ⊤ (S_subtle0 : Set (upperUnitriangularGroup (Fin 3) ℤ)) := by
    rw [hFl, hFr]; intro hEq
    have hmem : u3 2 2 0 ∈ ({u3 0 2 2, u3 1 1 2, u3 2 2 2} : Set _) := hEq ▸ Or.inl rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, u3_inj] at hmem; omega
  exact ⟨hS, hr, hFr, hFl, hne⟩

/-! ### Example `E:linearly` / `F:S3` -/

private theorem weight_add_parabolic {A B : upperUnitriangularGroup (Fin 3) ℤ}
    (hA : A ∈ natPoints (parabolicSubgroup 3)) (hB : B ∈ natPoints (parabolicSubgroup 3)) :
    weight (A * B) = weight A + weight B := by
  rcases exists_nat_p3 hA with ⟨a₁, b₁, rfl⟩
  rcases exists_nat_p3 hB with ⟨a₂, b₂, rfl⟩
  rw [p3_mul, ← Int.natCast_add, ← Int.natCast_add, weight_p3, weight_p3, weight_p3]
  simp; omega

/-- The weight-defined parabolic monoid
`S_linearly = {A ∈ P(3, ℕ) | weight A = 0 ∨ (Even (weight A) ∧ 2 ≤ weight A) ∨ 7 ≤ weight A}`. -/
def S_linearly : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) where
  carrier := {A ∈ natPoints (parabolicSubgroup 3) |
    weight A = 0 ∨ (Even (weight A) ∧ 2 ≤ weight A) ∨ 7 ≤ weight A}
  one_mem' := ⟨(natPoints _).one_mem, Or.inl (weight_one 3)⟩
  mul_mem' := by
    rintro A B ⟨hA, hAw⟩ ⟨hB, hBw⟩
    refine ⟨mul_mem hA hB, ?_⟩
    rw [weight_add_parabolic hA hB]
    rcases hAw with h1 | ⟨⟨k₁, _⟩, _⟩ | h1 <;> rcases hBw with h2 | ⟨⟨k₂, _⟩, _⟩ | h2
    · left; omega
    · right; left; exact ⟨⟨k₂, by omega⟩, by omega⟩
    · right; right; omega
    · right; left; exact ⟨⟨k₁, by omega⟩, by omega⟩
    · right; left; exact ⟨⟨k₁ + k₂, by omega⟩, by omega⟩
    · right; right; omega
    · right; right; omega
    · right; right; omega
    · right; right; omega

@[simp]
theorem mem_S_linearly {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ S_linearly ↔ A ∈ natPoints (parabolicSubgroup 3) ∧
      (weight A = 0 ∨ (Even (weight A) ∧ 2 ≤ weight A) ∨ 7 ≤ weight A) :=
  Iff.rfl

/-- Example `E:linearly` / `F:S3`: `S_linearly` is a unipotent numerical monoid in `P(3, ℕ)` with
`PF_t(S_linearly) = F_t(S_linearly) = {A ∈ P(3, ℕ) | weight A = 5}`, of cardinality `6`. -/
theorem example_E_linearly :
    IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_linearly ∧
      twoSidedPseudoFrobenius (parabolicSubgroup 3) S_linearly (S_linearly : Set _) =
        {A ∈ natPoints (parabolicSubgroup 3) | weight A = 5} ∧
      twoSidedFrobenius (parabolicSubgroup 3) (S_linearly : Set _) =
        {A ∈ natPoints (parabolicSubgroup 3) | weight A = 5} ∧
      ({A ∈ natPoints (parabolicSubgroup 3) | weight A = 5} :
        Set (upperUnitriangularGroup (Fin 3) ℤ)).ncard = 6 := by
  have hS : IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_linearly := by
    refine isUnipotentNumericalMonoid_parabolic_of_finite_gaps (fun _ h ↦ h.1) ?_
    refine (finite_weight_le 3 5).subset fun A ⟨hAN, hnot⟩ ↦ ⟨(mem_natPoints.mp hAN).2, ?_⟩
    rw [SetLike.mem_coe, mem_S_linearly] at hnot
    push Not at hnot
    have hnot' := hnot hAN
    by_contra hlt
    have hw6 : weight A = 6 := by omega
    have hwlt : weight A < 2 := hnot'.2.1 ⟨3, by omega⟩
    omega
  have hF_sub : {A ∈ natPoints (parabolicSubgroup 3) | weight A = 5} ⊆
      twoSidedFrobenius (parabolicSubgroup 3) (S_linearly : Set _) := by
    rintro A ⟨hAN, hwA⟩
    have hmul : ∀ X ∈ starSet (natPoints (parabolicSubgroup 3) : Set _), A * X ∈ S_linearly := by
      intro X hX
      rcases mem_starSet.mp hX with ⟨hXN, hX1⟩
      have hwX : 1 ≤ weight X := (weight_pos_iff (mem_natPoints.mp hXN).2).mpr hX1
      refine ⟨mul_mem hAN hXN, ?_⟩
      rw [weight_add_parabolic hAN hXN, hwA]
      by_cases hw1 : weight X = 1
      · right; left; exact ⟨⟨3, by omega⟩, by omega⟩
      · right; right; omega
    refine mem_twoSidedFrobenius.mpr ⟨hAN, fun hAS ↦ ?_, hmul, fun X hX ↦ ?_⟩
    · rcases hAS.2 with h0 | ⟨⟨k, _⟩, _⟩ | h7 <;> omega
    · rw [parabolicSubgroup_comm
        (mem_natPoints.mp (mem_starSet.mp hX).1).1 (mem_natPoints.mp hAN).1]
      exact hmul X hX
  have hPF_sub : twoSidedPseudoFrobenius (parabolicSubgroup 3) S_linearly (S_linearly : Set _) ⊆
      {A ∈ natPoints (parabolicSubgroup 3) | weight A = 5} := by
    intro A hA
    rcases mem_twoSidedPseudoFrobenius.mp hA with ⟨hAN, hnot, hL, _⟩
    refine ⟨hAN, ?_⟩
    have hnot' : ¬ (weight A = 0 ∨ (Even (weight A) ∧ 2 ≤ weight A) ∨ 7 ≤ weight A) :=
      fun h ↦ hnot ⟨hAN, h⟩
    have hp20 : p3 2 0 ∈ starSet (S_linearly : Set _) := by
      rw [mem_starSet, SetLike.mem_coe, mem_S_linearly, p3_mem_natPoints_parabolic, ← p3_one,
        ne_eq, p3_inj]
      refine ⟨⟨⟨by omega, by omega⟩, Or.inr (Or.inl ⟨⟨1, ?_⟩, ?_⟩)⟩, by omega⟩ <;>
        (rw [weight_p3]; decide)
    have hAp20 : A * p3 2 0 ∈ S_linearly := hL (p3 2 0) hp20
    have hw20 : weight (A * p3 2 0) = weight A + 2 := by
      rw [weight_add_parabolic hAN ((p3_mem_natPoints_parabolic 2 0).mpr (by omega)), weight_p3]
      simp
    have hcases : weight A = 1 ∨ weight A = 3 ∨ weight A = 5 := by
      by_contra hno
      rcases Nat.even_or_odd (weight A) with hEv | ⟨m, hm⟩
      · by_cases hz : weight A = 0
        · exact hnot' (Or.inl hz)
        · exact hnot' (Or.inr (Or.inl ⟨hEv, by omega⟩))
      · exact hnot' (Or.inr (Or.inr (by omega)))
    rcases hcases with hw1 | hw3 | hw5 <;>
      first | exact hw5 | (exfalso; rcases hAp20.2 with h0 | ⟨⟨k, _⟩, _⟩ | h7 <;> omega)
  have hPF_eq : twoSidedPseudoFrobenius (parabolicSubgroup 3) S_linearly (S_linearly : Set _) =
      {A ∈ natPoints (parabolicSubgroup 3) | weight A = 5} :=
    Set.Subset.antisymm hPF_sub
      (hF_sub.trans (twoSidedFrobenius_subset_twoSidedPseudoFrobenius hS.le_natPoints _))
  have hF_eq : twoSidedFrobenius (parabolicSubgroup 3) (S_linearly : Set _) =
      {A ∈ natPoints (parabolicSubgroup 3) | weight A = 5} :=
    Set.Subset.antisymm
      ((twoSidedFrobenius_subset_twoSidedPseudoFrobenius hS.le_natPoints _).trans hPF_sub) hF_sub
  have hcard : ({A ∈ natPoints (parabolicSubgroup 3) | weight A = 5} :
      Set (upperUnitriangularGroup (Fin 3) ℤ)).ncard = 6 := by
    let f : Fin 6 → upperUnitriangularGroup (Fin 3) ℤ :=
      fun i ↦ p3 (i.1 : ℤ) ((5 - i.1 : ℕ) : ℤ)
    have hinj : Function.Injective f := fun i j hEq ↦ by
      simp only [f, p3_inj] at hEq; exact Fin.ext (by omega)
    have himg : f '' Set.univ = {A ∈ natPoints (parabolicSubgroup 3) | weight A = 5} := by
      ext A
      simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq, f]
      refine ⟨?_, fun ⟨hAN, hwA⟩ ↦ ?_⟩
      · rintro ⟨i, rfl⟩
        refine ⟨(p3_mem_natPoints_parabolic _ _).mpr ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩,
          ?_⟩
        rw [weight_p3]; simp only [Int.toNat_natCast]; omega
      · rcases exists_nat_p3 hAN with ⟨a, b, rfl⟩
        rw [weight_p3] at hwA; simp only [Int.toNat_natCast] at hwA
        refine ⟨⟨a, by omega⟩, ?_⟩
        have hb : 5 - a = b := by omega
        rw [hb]
    rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
  exact ⟨hS, hPF_eq, hF_eq, hcard⟩

/-! ### Example `E:subtleexample1` -/

private def listN1 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1)]

/-- The irreducible non-commutative monoid `S_subtle1 = N₁ ∪ U(3, ℕ)_2` from Example
`E:subtleexample1`. -/
noncomputable def S_subtle1 : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) :=
  submonoidOfBox 2 listN1 (by decide) (by decide)

theorem u3_nat_mem_S_subtle1_iff (a b c : ℕ) :
    u3 a b c ∈ S_subtle1 ↔ 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c ∨
      (a, b, c) ∈ [(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1)] := by
  rw [S_subtle1, u3_nat_mem_submonoidOfBox_iff, inBoxSubBool, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  simp only [or_assoc]
  rfl

theorem isUnipotentNumericalMonoid_S_subtle1 : IsUnipotentNumericalMonoid ⊤ S_subtle1 :=
  isUnipotentNumericalMonoid_top_of_fundamental_le submonoidOfBox_le_unipotentNatMonoid
    (fundamentalMonoid_le_submonoidOfBox (by decide))

/-- Example `E:subtleexample1`: `S_subtle1` is an irreducible unipotent numerical monoid with
4 gaps, `F_l = F_r = F_t = {u3 1 1 1}`, `PF_r = {u3 0 0 1, u3 1 1 1}`,
`PF_l = {u3 1 0 0, u3 1 1 1}`, `PF_l ≠ PF_r`, and `|PF_l ∩ PF_r| = 1`. -/
theorem example_E_subtleexample1 :
    IsUnipotentNumericalMonoid ⊤ S_subtle1 ∧
      gaps ⊤ S_subtle1 = {u3 0 0 1, u3 0 1 0, u3 1 0 0, u3 1 1 1} ∧
      IsIrreducible ⊤ S_subtle1 ∧
      (leftFrobenius ⊤ (S_subtle1 : Set (upperUnitriangularGroup (Fin 3) ℤ)) = {u3 1 1 1} ∧
        rightFrobenius ⊤ (S_subtle1 : Set (upperUnitriangularGroup (Fin 3) ℤ)) = {u3 1 1 1} ∧
        twoSidedFrobenius ⊤ (S_subtle1 : Set (upperUnitriangularGroup (Fin 3) ℤ)) =
          {u3 1 1 1}) ∧
      rightPseudoFrobenius ⊤ S_subtle1 (S_subtle1 : Set (upperUnitriangularGroup (Fin 3) ℤ)) =
        {u3 0 0 1, u3 1 1 1} ∧
      leftPseudoFrobenius ⊤ S_subtle1 (S_subtle1 : Set (upperUnitriangularGroup (Fin 3) ℤ)) =
        {u3 1 0 0, u3 1 1 1} ∧
      (leftPseudoFrobenius ⊤ S_subtle1 (S_subtle1 : Set (upperUnitriangularGroup (Fin 3) ℤ)) ≠
        rightPseudoFrobenius ⊤ S_subtle1 (S_subtle1 : Set (upperUnitriangularGroup (Fin 3) ℤ)) ∧
        (leftPseudoFrobenius ⊤ S_subtle1 (S_subtle1 : Set (upperUnitriangularGroup (Fin 3) ℤ)) ∩
          rightPseudoFrobenius ⊤ S_subtle1
            (S_subtle1 : Set (upperUnitriangularGroup (Fin 3) ℤ))).ncard = 1) := by
  have hS := isUnipotentNumericalMonoid_S_subtle1
  have hgaps : gaps ⊤ S_subtle1 = {u3 0 0 1, u3 0 1 0, u3 1 0 0, u3 1 1 1} := by
    rw [S_subtle1, frob_image_of_bool (gaps_submonoidOfBox_iff (k := 2) (L := listN1))
      [(0, 0, 1), (0, 1, 0), (1, 0, 0), (1, 1, 1)] (by decide) (by decide)]
    ext A; simp [eq_comm]
  have hFr : rightFrobenius ⊤ (S_subtle1 : Set (upperUnitriangularGroup (Fin 3) ℤ)) =
      {u3 1 1 1} := by
    rw [S_subtle1, frob_image_of_bool mem_rightFrobenius_submonoidOfBox_iff
      [(1, 1, 1)] (by decide) (by decide)]
    ext A; simp
  have hFl : leftFrobenius ⊤ (S_subtle1 : Set (upperUnitriangularGroup (Fin 3) ℤ)) =
      {u3 1 1 1} := by
    rw [S_subtle1, frob_image_of_bool mem_leftFrobenius_submonoidOfBox_iff
      [(1, 1, 1)] (by decide) (by decide)]
    ext A; simp
  have hFt : twoSidedFrobenius ⊤ (S_subtle1 : Set (upperUnitriangularGroup (Fin 3) ℤ)) =
      {u3 1 1 1} := by
    rw [twoSidedFrobenius_eq_inter, hFl, hFr, Set.inter_self]
  have hIrr : IsIrreducible ⊤ S_subtle1 := by
    refine isIrreducible_of_twoSidedFrobenius_card_one hS (by rw [hFt, Set.ncard_singleton])
      fun A hA ↦ ?_
    rw [hgaps] at hA; rw [hFt]
    rcases hA with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨u3 1 1 1, rfl, u3 0 0 1, rfl, u3 1 1 0,
        by simpa using (u3_nat_mem_S_subtle1_iff 1 1 0).mpr (by decide), by simp⟩
    · exact Or.inl ⟨u3 1 1 1, rfl, u3 0 1 0, rfl, u3 1 0 1,
        by simpa using (u3_nat_mem_S_subtle1_iff 1 0 1).mpr (by decide), by simp⟩
    · exact Or.inr ⟨u3 1 1 1, rfl, u3 0 1 1,
        by simpa using (u3_nat_mem_S_subtle1_iff 0 1 1).mpr (by decide), u3 1 0 0, rfl, by simp⟩
    · exact Or.inl ⟨u3 1 1 1, rfl, u3 1 1 1, rfl, 1, S_subtle1.one_mem, mul_one _⟩
  have hPFr : rightPseudoFrobenius ⊤ S_subtle1 (S_subtle1 : Set _) = {u3 0 0 1, u3 1 1 1} := by
    rw [S_subtle1, frob_image_of_bool mem_rightPseudoFrobenius_submonoidOfBox_iff
      [(0, 0, 1), (1, 1, 1)] (by decide) (by decide)]
    ext A; simp [eq_comm]
  have hPFl : leftPseudoFrobenius ⊤ S_subtle1 (S_subtle1 : Set _) = {u3 1 0 0, u3 1 1 1} := by
    rw [S_subtle1, frob_image_of_bool mem_leftPseudoFrobenius_submonoidOfBox_iff
      [(1, 0, 0), (1, 1, 1)] (by decide) (by decide)]
    ext A; simp [eq_comm]
  have hPFne : leftPseudoFrobenius ⊤ S_subtle1 (S_subtle1 : Set _) ≠
      rightPseudoFrobenius ⊤ S_subtle1 (S_subtle1 : Set _) := by
    rw [hPFl, hPFr]; intro hEq
    have hmem : u3 1 0 0 ∈ ({u3 0 0 1, u3 1 1 1} : Set _) := hEq ▸ Or.inl rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, u3_inj] at hmem; omega
  have hPFinter : (leftPseudoFrobenius ⊤ S_subtle1 (S_subtle1 : Set _) ∩
      rightPseudoFrobenius ⊤ S_subtle1 (S_subtle1 : Set _)).ncard = 1 := by
    rw [hPFl, hPFr]
    have hinter : ({u3 1 0 0, u3 1 1 1} : Set _) ∩ {u3 0 0 1, u3 1 1 1} = {u3 1 1 1} := by
      ext X
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ h ▸ ⟨Or.inr rfl, Or.inr rfl⟩⟩
      rintro ⟨h1 | h1, h2 | h2⟩ <;> subst_vars <;> first | rfl | (rw [u3_inj] at h2; omega)
    rw [hinter, Set.ncard_singleton]
  exact ⟨hS, hgaps, hIrr, ⟨hFl, hFr, hFt⟩, hPFr, hPFl, hPFne, hPFinter⟩

/-! ### Example `E:subtleexample2` -/

private def listN2 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3), (1, 0, 2), (1, 1, 1), (1, 1, 2), (1, 1, 3),
   (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 3, 3), (2, 0, 1), (2, 0, 2),
   (2, 1, 2), (2, 1, 3), (2, 2, 1), (2, 2, 2), (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 3),
   (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)]

private def listG2 : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 1, 2), (0, 1, 3), (0, 2, 0), (0, 2, 1),
   (0, 2, 3), (0, 3, 0), (0, 3, 1), (0, 3, 2), (1, 0, 0), (1, 0, 1), (1, 0, 3), (1, 1, 0),
   (1, 2, 0), (1, 3, 0), (2, 0, 0), (2, 0, 3), (2, 1, 0), (2, 1, 1), (2, 2, 0), (2, 3, 0),
   (2, 3, 1), (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 1, 0), (3, 2, 0), (3, 3, 0), (3, 3, 1)]

/-- The rank-3 monoid `S_subtle2 = N₂ ∪ U(3, ℕ)_4` from Example `E:subtleexample2`. -/
noncomputable def S_subtle2 : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) :=
  submonoidOfBox 4 listN2 (by decide) (by decide)

theorem u3_nat_mem_S_subtle2_iff (a b c : ℕ) :
    u3 a b c ∈ S_subtle2 ↔ 4 ≤ a ∨ 4 ≤ b ∨ 4 ≤ c ∨
      (a, b, c) ∈ [(0, 0, 0), (0, 1, 1), (0, 2, 2), (0, 3, 3), (1, 0, 2), (1, 1, 1),
        (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2),
        (1, 3, 3), (2, 0, 1), (2, 0, 2), (2, 1, 2), (2, 1, 3), (2, 2, 1), (2, 2, 2),
        (2, 2, 3), (2, 3, 2), (2, 3, 3), (3, 0, 3), (3, 1, 1), (3, 1, 2), (3, 1, 3),
        (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 3, 2), (3, 3, 3)] := by
  rw [S_subtle2, u3_nat_mem_submonoidOfBox_iff, inBoxSubBool, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  simp only [or_assoc]
  rfl

/-- Example `E:subtleexample2`: `S_subtle2` is a reducible unipotent numerical monoid with
`r(S_subtle2) = 4`, `n(S_subtle2) = 32 = g(S_subtle2)`, and `1 < |F_t(S_subtle2)|`. -/
theorem example_E_subtleexample2 :
    IsUnipotentNumericalMonoid ⊤ S_subtle2 ∧
      generatingNumber ⊤ S_subtle2 = 4 ∧
      sporadicity ⊤ S_subtle2 = 32 ∧
      genus ⊤ S_subtle2 = 32 ∧
      (u3 0 2 3 ∈ twoSidedFrobenius ⊤ (S_subtle2 : Set (upperUnitriangularGroup (Fin 3) ℤ)) ∧
        u3 0 3 2 ∈ twoSidedFrobenius ⊤ (S_subtle2 : Set (upperUnitriangularGroup (Fin 3) ℤ)) ∧
        u3 0 2 3 ≠ u3 0 3 2 ∧
        1 < (twoSidedFrobenius ⊤ (S_subtle2 : Set (upperUnitriangularGroup (Fin 3) ℤ))).ncard) ∧
      ¬ IsIrreducible ⊤ S_subtle2 := by
  have hS : IsUnipotentNumericalMonoid ⊤ S_subtle2 :=
    isUnipotentNumericalMonoid_top_of_fundamental_le submonoidOfBox_le_unipotentNatMonoid
      (fundamentalMonoid_le_submonoidOfBox (by decide))
  have hr : generatingNumber ⊤ S_subtle2 = 4 :=
    generatingNumber_eq_of_fundamental_le hS (by decide)
      (fundamentalMonoid_le_submonoidOfBox (by decide)) (fun h ↦ by
        have h' : u3 (3 : ℕ) (0 : ℕ) (0 : ℕ) ∈ S_subtle2 := by simpa using h
        rw [u3_nat_mem_S_subtle2_iff] at h'; revert h'; decide)
  have hL2 : ∀ t ∈ listN2, t.1 < 4 ∧ t.2.1 < 4 ∧ t.2.2 < 4 := by decide
  have hS2_mem := u3_nat_mem_S_subtle2_iff
  have hspor : sporadicSet ⊤ S_subtle2 =
      (fun t : ℕ × ℕ × ℕ ↦ u3 t.1 t.2.1 t.2.2) '' {t | t ∈ listN2} := by
    rw [sporadicSet_def, hr]
    ext A
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, SetLike.mem_coe,
      Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | ⟨hAS, hAnotF⟩)
      · exact ⟨(0, 0, 0), by decide, by simp⟩
      · rcases exists_nat_u3 hAS.1 with ⟨a, b, c, rfl⟩
        rw [hS2_mem] at hAS
        rw [u3_mem_fundamentalMonoid_iff (by decide)] at hAnotF
        push Not at hAnotF
        have hnn : (0 : ℤ) ≤ a ∧ (0 : ℤ) ≤ b ∧ (0 : ℤ) ≤ c :=
          ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, Int.natCast_nonneg _⟩
        have hlt := hAnotF hnn
        rcases hAS with h | h | h | hin <;>
          first | exact ⟨(a, b, c), hin, rfl⟩ | (exfalso; omega)
    · rintro ⟨⟨a, b, c⟩, ht, rfl⟩
      by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
      · rcases h0 with ⟨rfl, rfl, rfl⟩; exact Or.inl (by simp)
      · right
        have hlt := hL2 (a, b, c) ht
        refine ⟨(hS2_mem _ _ _).mpr (Or.inr (Or.inr (Or.inr ht))), ?_⟩
        rw [u3_mem_fundamentalMonoid_iff (by decide)]
        rintro ⟨_, hcase⟩
        rcases hcase with ⟨h1, h2, h3⟩ | h | h | h
        · exact h0 ⟨Int.natCast_eq_zero.mp h1, Int.natCast_eq_zero.mp h2,
            Int.natCast_eq_zero.mp h3⟩
        all_goals omega
  have hspor_card : sporadicity ⊤ S_subtle2 = 32 := by
    rw [sporadicity_def, hspor, ncard_image_u3_of_nodup (by decide)]; decide
  have hgaps : gaps ⊤ S_subtle2 =
      (fun t : ℕ × ℕ × ℕ ↦ u3 t.1 t.2.1 t.2.2) '' {t | t ∈ listG2} := by
    rw [S_subtle2]
    exact frob_image_of_bool (gaps_submonoidOfBox_iff (k := 4) (L := listN2))
      listG2 (by decide) (by decide)
  have hgen_card : genus ⊤ S_subtle2 = 32 := by
    rw [genus_def, hgaps, ncard_image_u3_of_nodup (by decide)]; decide
  have hFt2 : ∀ {a b c : ℕ}, a < 4 → b < 4 → c < 4 →
      frobBoxBool 4 listN2 (boxList 4) true (a, b, c) = true →
      frobBoxBool 4 listN2 (boxList 4) false (a, b, c) = true →
      u3 a b c ∈ twoSidedFrobenius ⊤ (S_subtle2 : Set (upperUnitriangularGroup (Fin 3) ℤ)) :=
    fun ha hb hc hl hr ↦ by
      rw [twoSidedFrobenius_eq_inter, Set.mem_inter_iff, S_subtle2,
        mem_leftFrobenius_submonoidOfBox_iff, mem_rightFrobenius_submonoidOfBox_iff]
      exact ⟨⟨_, _, _, ha, hb, hc, rfl, hl⟩, ⟨_, _, _, ha, hb, hc, rfl, hr⟩⟩
  have h023 : u3 0 2 3 ∈ twoSidedFrobenius ⊤ (S_subtle2 : Set _) :=
    hFt2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h032 : u3 0 3 2 ∈ twoSidedFrobenius ⊤ (S_subtle2 : Set _) :=
    hFt2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne : u3 0 2 3 ≠ u3 0 3 2 := by rw [ne_eq, u3_inj]; omega
  have hFcard :
      1 < (twoSidedFrobenius ⊤ (S_subtle2 : Set (upperUnitriangularGroup (Fin 3) ℤ))).ncard := by
    have hsub : ({u3 0 2 3, u3 0 3 2} : Set _) ⊆ twoSidedFrobenius ⊤ (S_subtle2 : Set _) := by
      rintro A (rfl | rfl) <;> assumption
    have hle := Set.ncard_le_ncard hsub (twoSidedFrobenius_finite hS)
    rw [Set.ncard_pair hne] at hle
    exact lt_of_lt_of_le (by decide) hle
  have hnotIrr : ¬ IsIrreducible ⊤ S_subtle2 := fun hIrr ↦ by
    have hproper : S_subtle2 ≠ natPoints ⊤ := fun hEq ↦ by
      have hmem : u3 0 2 3 ∈ natPoints ⊤ := by
        rw [natPoints_top, u3_mem_unipotentNatMonoid_iff]; omega
      rw [← hEq] at hmem
      exact (mem_twoSidedFrobenius.mp h023).2.1 hmem
    have h1 := (theorem_intro_T6 hIrr hproper).2
    omega
  exact ⟨hS, hr, hspor_card, hgen_card, ⟨h023, h032, hne, hFcard⟩, hnotIrr⟩

end Papers.arxiv_2407_06319
