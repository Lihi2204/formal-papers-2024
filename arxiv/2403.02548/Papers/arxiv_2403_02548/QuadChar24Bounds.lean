module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Martin, Chau Nguyen, "The least
   primary factor of the multiplicative group", arXiv:2403.02548v1,
   https://arxiv.org/abs/2403.02548v1. Copyright © 2024 Greg Martin, Chau Nguyen (retained under
   CC BY 4.0: https://creativecommons.org/licenses/by/4.0/), provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct

/-!
# Rigorous Rational Enclosures for $L(1, \chi)$ Modulo $24$

Explicit construction of the eight real quadratic Dirichlet characters modulo $24$ together with
rigorous rational enclosures for $L(1, \chi)$ on the seven nonprincipal characters, via centered
period-$24$ block summation. These bounds are used in `Papers.arxiv_2403_02548.EulerFactorsQ4`
and `Papers.arxiv_2403_02548.EulerFactorsQ5` to prove strict counterexamples to the printed
overlapping-exponent character products for $C_4$ and $C_5$ in Greg Martin and Chau Nguyen,
*The least primary factor of the multiplicative group*, `arXiv:2403.02548v1`. All results are
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_02548.quadChar24Sign` — computable sign table for all $8$ characters
  modulo $24$.
* `Papers.arxiv_2403_02548.quadChar24` — realization as `DirichletCharacter ℂ 24` with
  `quadChar24_apply_nat`, `quadChar24_eq_one_iff`, `quadChar24_injective`,
  `quadChar24_surjective`.
* `Papers.arxiv_2403_02548.quadChar24_LFunction_one_re_bounds` — rigorous rational enclosures
  for $\mathrm{Re}\,L(1, \chi)$ on all $7$ nonprincipal characters modulo $24$.
* `Papers.arxiv_2403_02548.quadChar24_mod12_ratio_lt_one` and
  `Papers.arxiv_2403_02548.quadChar24_mod24_ratio_lt` — strict product inequalities for the
  $q = 4$ and $q = 5$ overlapping-exponent erratum witnesses.
-/

public section

open Filter Topology

namespace Papers.arxiv_2403_02548

/-- Computable sign table for the $8$ real quadratic Dirichlet characters modulo $24$,
indexed by $(a, b, c) \in \mathrm{Bool}^3$ via values on
$19, 13, 17 \in (\mathbb{Z}/24\mathbb{Z})^\times$. -/
def quadChar24Sign (a b c : Bool) (n : ℕ) : ℤ :=
  match n % 24 with
  | 1  => 1
  | 19 => if a then -1 else 1
  | 13 => if b then -1 else 1
  | 7  => if xor a b then -1 else 1
  | 17 => if c then -1 else 1
  | 11 => if xor a c then -1 else 1
  | 5  => if xor b c then -1 else 1
  | 23 => if xor (xor a b) c then -1 else 1
  | _  => 0

/-- Definitional unfolding of `quadChar24Sign`. -/
theorem quadChar24Sign_def (a b c : Bool) (n : ℕ) :
    quadChar24Sign a b c n =
      match n % 24 with
      | 1  => 1
      | 19 => if a then -1 else 1
      | 13 => if b then -1 else 1
      | 7  => if xor a b then -1 else 1
      | 17 => if c then -1 else 1
      | 11 => if xor a c then -1 else 1
      | 5  => if xor b c then -1 else 1
      | 23 => if xor (xor a b) c then -1 else 1
      | _  => 0 := by
  rfl

private lemma quadChar24Sign_mod (a b c : Bool) (n : ℕ) :
    quadChar24Sign a b c (n % 24) = quadChar24Sign a b c n := by simp [quadChar24Sign]

private lemma quadChar24Sign_mul_fin :
    ∀ (a b c : Bool) (x y : Fin 24),
      quadChar24Sign a b c (x.1 * y.1) = quadChar24Sign a b c x.1 * quadChar24Sign a b c y.1 := by
  decide

private lemma quadChar24Sign_eq_zero_iff_fin :
    ∀ (a b c : Bool) (x : Fin 24), quadChar24Sign a b c x.1 = 0 ↔ ¬Nat.Coprime x.1 24 := by
  decide

private lemma quadChar24Sign_sum_range :
    ∀ (a b c : Bool), (a ≠ false ∨ b ≠ false ∨ c ≠ false) →
      ∑ r ∈ Finset.range 24, quadChar24Sign a b c r = 0 := by
  decide

private lemma quadChar24Sign_abs_fin :
    ∀ (a b c : Bool) (r : Fin 24),
      |quadChar24Sign a b c r.1| = if Nat.Coprime r.1 24 then 1 else 0 := by
  decide

private lemma sum_coprime24_dist_twelve :
    ∑ r ∈ Finset.range 24, (if Nat.Coprime r 24 then |(12 : ℤ) - r| else 0) = 48 := by
  decide

/-- Realization of each sign triple $(a, b, c) \in \mathrm{Bool}^3$ as a
`DirichletCharacter ℂ 24`. -/
noncomputable def quadChar24 (a b c : Bool) : DirichletCharacter ℂ 24 where
  toFun x := (quadChar24Sign a b c x.val : ℂ)
  map_one' := by
    change (quadChar24Sign a b c (1 : ZMod 24).val : ℂ) = 1
    rw [show (1 : ZMod 24).val = 1 by decide]; simp [quadChar24Sign]
  map_mul' x y := by
    have hmul := quadChar24Sign_mul_fin a b c ⟨x.val, x.val_lt⟩ ⟨y.val, y.val_lt⟩
    change (quadChar24Sign a b c (x * y).val : ℂ) = _
    rw [ZMod.val_mul, quadChar24Sign_mod, hmul, Int.cast_mul]
  map_nonunit' x hx := by
    have hncop : ¬Nat.Coprime x.val 24 := by
      rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact_mod_cast (quadChar24Sign_eq_zero_iff_fin a b c ⟨x.val, x.val_lt⟩).mpr hncop

/-- Evaluation of `quadChar24` on a natural number. -/
@[simp] theorem quadChar24_apply_nat (a b c : Bool) (n : ℕ) :
    quadChar24 a b c (n : ℕ) = (quadChar24Sign a b c n : ℂ) := by
  change (quadChar24Sign a b c ((n : ZMod 24).val) : ℂ) = _
  rw [ZMod.val_natCast, quadChar24Sign_mod]

/-- `quadChar24 a b c` is the principal character iff `a = b = c = false`. -/
theorem quadChar24_eq_one_iff (a b c : Bool) :
    quadChar24 a b c = 1 ↔ a = false ∧ b = false ∧ c = false := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h19 : quadChar24Sign a b c 19 = 1 := Int.cast_injective (α := ℂ) (by
      rw [← quadChar24_apply_nat, h, Int.cast_one]; exact MulChar.one_apply (by decide))
    have h13 : quadChar24Sign a b c 13 = 1 := Int.cast_injective (α := ℂ) (by
      rw [← quadChar24_apply_nat, h, Int.cast_one]; exact MulChar.one_apply (by decide))
    have h17 : quadChar24Sign a b c 17 = 1 := Int.cast_injective (α := ℂ) (by
      rw [← quadChar24_apply_nat, h, Int.cast_one]; exact MulChar.one_apply (by decide))
    clear h; revert a b c h19 h13 h17; decide
  · rintro ⟨rfl, rfl, rfl⟩
    ext u; rw [MulChar.one_apply_coe]
    have hu : Nat.Coprime (u : ZMod 24).val 24 := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact u.isUnit
    have hval : ∀ x : Fin 24, Nat.Coprime x.1 24 → quadChar24Sign false false false x.1 = 1 := by
      decide
    change (quadChar24Sign false false false (u : ZMod 24).val : ℂ) = 1
    exact_mod_cast hval ⟨(u : ZMod 24).val, (u : ZMod 24).val_lt⟩ hu

/-- Distinct sign triples give distinct Dirichlet characters modulo $24$. -/
theorem quadChar24_injective :
    Function.Injective (fun t : Bool × Bool × Bool ↦ quadChar24 t.1 t.2.1 t.2.2) := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have h19 : quadChar24Sign a₁ b₁ c₁ 19 = quadChar24Sign a₂ b₂ c₂ 19 := Int.cast_injective (α := ℂ)
    (by simpa only [quadChar24_apply_nat] using
      congrArg (fun χ : DirichletCharacter ℂ 24 ↦ χ (19 : ℕ)) h)
  have h13 : quadChar24Sign a₁ b₁ c₁ 13 = quadChar24Sign a₂ b₂ c₂ 13 := Int.cast_injective (α := ℂ)
    (by simpa only [quadChar24_apply_nat] using
      congrArg (fun χ : DirichletCharacter ℂ 24 ↦ χ (13 : ℕ)) h)
  have h17 : quadChar24Sign a₁ b₁ c₁ 17 = quadChar24Sign a₂ b₂ c₂ 17 := Int.cast_injective (α := ℂ)
    (by simpa only [quadChar24_apply_nat] using
      congrArg (fun χ : DirichletCharacter ℂ 24 ↦ χ (17 : ℕ)) h)
  clear h; revert a₁ b₁ c₁ a₂ b₂ c₂ h19 h13 h17; decide

/-- Every Dirichlet character modulo $24$ is of the form `quadChar24 a b c`. -/
theorem quadChar24_surjective :
    Function.Surjective (fun t : Bool × Bool × Bool ↦ quadChar24 t.1 t.2.1 t.2.2) := by
  have hfin : Finite (DirichletCharacter ℂ 24) :=
    Nat.finite_of_card_ne_zero (by
      rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 24]; decide)
  let _ : Fintype (DirichletCharacter ℂ 24) := Fintype.ofFinite _
  have hcard : Fintype.card (Bool × Bool × Bool) = Fintype.card (DirichletCharacter ℂ 24) := by
    rw [← Nat.card_eq_fintype_card (α := DirichletCharacter ℂ 24),
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 24]
    decide
  exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨quadChar24_injective, hcard⟩).2

/-- Uniform centered-block period-24 truncation bound for every nontrivial Dirichlet character
modulo $24$: for $M_0 \ge 1$,
$\left\|L(1, \chi) - \sum_{n = 1}^{24 M_0} \frac{\chi(n)}{n}\right\| \le \frac{1}{12 M_0 - 3}$. -/
private lemma norm_LFunction_one_sub_partialSum24_le {a b c : Bool}
    (hne : a ≠ false ∨ b ≠ false ∨ c ≠ false) {M₀ : ℕ} (hM₀ : 1 ≤ M₀) :
    ‖(quadChar24 a b c).LFunction 1 -
        ∑ n ∈ Finset.Icc 1 (24 * M₀), (quadChar24Sign a b c n : ℂ) / (n : ℂ)‖ ≤
      1 / (12 * (M₀ : ℝ) - 3) := by
  have hχ : quadChar24 a b c ≠ 1 := fun h ↦ by
    have ⟨ha, hb, hc⟩ := (quadChar24_eq_one_iff a b c).mp h
    rcases hne with h' | h' | h' <;> exact h' (by assumption)
  let S : ℕ → ℂ := fun K ↦ ∑ n ∈ Finset.Icc 1 (24 * K), (quadChar24Sign a b c n : ℂ) / (n : ℂ)
  have htend : Tendsto S atTop (𝓝 ((quadChar24 a b c).LFunction 1)) := by
    have hbase := DirichletCharacter.tendsto_sum_Icc_div_LFunction_one (quadChar24 a b c) hχ
    have hmul : Tendsto (fun K : ℕ ↦ 24 * K) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun K hK ↦ by omega⟩
    refine (hbase.comp hmul).congr fun K ↦ ?_
    simp only [Function.comp_apply, S]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [quadChar24_apply_nat]
  have hS_eq_blocks (K : ℕ) :
      S K = ∑ m ∈ Finset.range K,
        ∑ r ∈ Finset.range 24, (quadChar24Sign a b c r : ℂ) / ((24 * m + r : ℕ) : ℂ) := by
    induction K with
    | zero => simp [S]
    | succ K ih =>
      rw [Finset.sum_range_succ, ← ih]; simp only [S]
      have hsplit : Finset.Icc 1 (24 * (K + 1)) =
          Finset.Icc 1 (24 * K) ∪ Finset.Icc (24 * K + 1) (24 * K + 24) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (24 * K)) (Finset.Icc (24 * K + 1) (24 * K + 24)) := by
        rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]; congr 1
      have htop : quadChar24Sign a b c (24 * K + 24) = 0 := by
        rw [← quadChar24Sign_mod, show (24 * K + 24) % 24 = 0 by omega]; simp [quadChar24Sign]
      have h0' : quadChar24Sign a b c (24 * K) = 0 := by
        rw [← quadChar24Sign_mod, Nat.mul_mod_right]; simp [quadChar24Sign]
      have hIco : ∑ n ∈ Finset.Icc (24 * K + 1) (24 * K + 24),
          (quadChar24Sign a b c n : ℂ) / (n : ℂ) =
          ∑ n ∈ Finset.Ico (24 * K) (24 * K + 24),
            (quadChar24Sign a b c n : ℂ) / (n : ℂ) := by
        have h1 : Finset.Icc (24 * K + 1) (24 * K + 24) =
            insert (24 * K + 24) (Finset.Ico (24 * K + 1) (24 * K + 24)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
        have h2 : Finset.Ico (24 * K) (24 * K + 24) =
            insert (24 * K) (Finset.Ico (24 * K + 1) (24 * K + 24)) := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), htop, h0']; simp
      rw [hIco]
      refine Finset.sum_bij (fun n _ ↦ n - 24 * K)
        (fun n hn ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega)
        (fun n₁ hn₁ n₂ hn₂ h ↦ by simp only [Finset.mem_Ico] at hn₁ hn₂; omega)
        (fun r hr ↦ ⟨24 * K + r, by simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢; omega,
          by omega⟩)
        fun n hn ↦ by
          simp only [Finset.mem_Ico] at hn
          have heq : 24 * K + (n - 24 * K) = n := by omega
          have hmod : n % 24 = (n - 24 * K) % 24 := by omega
          rw [heq, ← quadChar24Sign_mod, hmod, quadChar24Sign_mod]
  have hblock_le (m : ℕ) (hm : 1 ≤ m) :
      ‖∑ r ∈ Finset.range 24, (quadChar24Sign a b c r : ℂ) / ((24 * m + r : ℕ) : ℂ)‖ ≤
        (1 / 12 : ℝ) * (1 / ((m : ℝ) - 1 / 4) - 1 / ((m : ℝ) + 3 / 4)) := by
    have hzero : ∑ r ∈ Finset.range 24, (quadChar24Sign a b c r : ℂ) = 0 := by
      exact_mod_cast quadChar24Sign_sum_range a b c hne
    have hcenter :
        ∑ r ∈ Finset.range 24, (quadChar24Sign a b c r : ℂ) / ((24 * m + r : ℕ) : ℂ) =
          ∑ r ∈ Finset.range 24, (quadChar24Sign a b c r : ℂ) *
            (1 / ((24 * m + r : ℕ) : ℂ) - 1 / ((24 * m + 12 : ℕ) : ℂ)) := by
      have hsub : ∑ r ∈ Finset.range 24,
          (quadChar24Sign a b c r : ℂ) * (1 / ((24 * m + 12 : ℕ) : ℂ)) = 0 := by
        rw [← Finset.sum_mul, hzero, zero_mul]
      calc _ = ∑ r ∈ Finset.range 24, (quadChar24Sign a b c r : ℂ) *
              (1 / ((24 * m + r : ℕ) : ℂ)) := Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ r ∈ Finset.range 24, (quadChar24Sign a b c r : ℂ) *
              (1 / ((24 * m + r : ℕ) : ℂ))) -
            (∑ r ∈ Finset.range 24, (quadChar24Sign a b c r : ℂ) *
              (1 / ((24 * m + 12 : ℕ) : ℂ))) := by rw [hsub, sub_zero]
        _ = _ := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcenter]
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hden_pos : (0 : ℝ) < 576 * (m : ℝ) * ((m : ℝ) + 1 / 2) := by positivity
    calc ‖∑ r ∈ Finset.range 24, (quadChar24Sign a b c r : ℂ) *
            (1 / ((24 * m + r : ℕ) : ℂ) - 1 / ((24 * m + 12 : ℕ) : ℂ))‖
        ≤ ∑ r ∈ Finset.range 24, ‖(quadChar24Sign a b c r : ℂ) *
            (1 / ((24 * m + r : ℕ) : ℂ) - 1 / ((24 * m + 12 : ℕ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range 24,
            ((if Nat.Coprime r 24 then |(12 : ℤ) - r| else 0 : ℤ) : ℝ) /
              (576 * (m : ℝ) * ((m : ℝ) + 1 / 2)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr24 : r < 24 := Finset.mem_range.mp hr
          rw [norm_mul, Complex.norm_intCast]
          have habs := quadChar24Sign_abs_fin a b c ⟨r, hr24⟩
          dsimp only at habs
          split_ifs at habs ⊢
          · have habs' : (|quadChar24Sign a b c r| : ℝ) = 1 := by exact_mod_cast habs
            rw [habs', one_mul]
            have hreal_diff :
                1 / ((24 * m + r : ℕ) : ℂ) - 1 / ((24 * m + 12 : ℕ) : ℂ) =
                  ((((12 : ℤ) - r : ℤ) : ℝ) / (((24 * m + r : ℝ) * (24 * m + 12 : ℝ))) : ℝ) := by
              have hne1 : ((24 * m + r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hne2 : ((24 * m + 12 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              rw [div_sub_div _ _ hne1 hne2]; push_cast; ring
            rw [hreal_diff, Complex.norm_real, Real.norm_eq_abs, abs_div,
              abs_of_pos (by positivity : (0 : ℝ) < (24 * m + r) * (24 * m + 12))]
            push_cast
            refine div_le_div_of_nonneg_left (abs_nonneg _) hden_pos ?_
            have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
            nlinarith
          · have habs' : (|quadChar24Sign a b c r| : ℝ) = 0 := by exact_mod_cast habs
            rw [habs', zero_mul]; simp
      _ = 48 / (576 * (m : ℝ) * ((m : ℝ) + 1 / 2)) := by
          rw [← Finset.sum_div]; congr 1; exact_mod_cast sum_coprime24_dist_twelve
      _ ≤ (1 / 12 : ℝ) * (1 / ((m : ℝ) - 1 / 4) - 1 / ((m : ℝ) + 3 / 4)) := by
          have hm1 : (0 : ℝ) < (m : ℝ) - 1 / 4 := by linarith
          have hm2 : (0 : ℝ) < (m : ℝ) + 3 / 4 := by linarith
          have heq1 : 48 / (576 * (m : ℝ) * ((m : ℝ) + 1 / 2)) =
              (1 / 12 : ℝ) * (1 / ((m : ℝ) * ((m : ℝ) + 1 / 2))) := by
            have hne : (m : ℝ) * ((m : ℝ) + 1 / 2) ≠ 0 := by positivity
            field_simp [hne]; ring
          have heq2 : 1 / ((m : ℝ) - 1 / 4) - 1 / ((m : ℝ) + 3 / 4) =
              1 / (((m : ℝ) - 1 / 4) * ((m : ℝ) + 3 / 4)) := by
            rw [div_sub_div _ _ hm1.ne' hm2.ne']; ring
          rw [heq1, heq2]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact one_div_le_one_div_of_le (mul_pos hm1 hm2) (by nlinarith)
  have htail : ∀ K : ℕ, M₀ ≤ K → ‖S K - S M₀‖ ≤ 1 / (12 * (M₀ : ℝ) - 3) := fun K hMK ↦ by
    have hdiff : S K - S M₀ =
        ∑ m ∈ Finset.Ico M₀ K,
          ∑ r ∈ Finset.range 24, (quadChar24Sign a b c r : ℂ) / ((24 * m + r : ℕ) : ℂ) := by
      rw [hS_eq_blocks K, hS_eq_blocks M₀, ← Finset.sum_range_add_sum_Ico _ hMK,
        add_sub_cancel_left]
    rw [hdiff]
    calc ‖∑ m ∈ Finset.Ico M₀ K,
            ∑ r ∈ Finset.range 24, (quadChar24Sign a b c r : ℂ) / ((24 * m + r : ℕ) : ℂ)‖
        ≤ ∑ m ∈ Finset.Ico M₀ K,
            ‖∑ r ∈ Finset.range 24, (quadChar24Sign a b c r : ℂ) / ((24 * m + r : ℕ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico M₀ K,
            (1 / 12 : ℝ) * (1 / ((m : ℝ) - 1 / 4) - 1 / ((m : ℝ) + 3 / 4)) :=
          Finset.sum_le_sum fun m hm ↦ hblock_le m (le_trans hM₀ (Finset.mem_Ico.mp hm).1)
      _ = (1 / 12 : ℝ) * (1 / ((M₀ : ℝ) - 1 / 4) - 1 / ((K : ℝ) - 1 / 4)) := by
          rw [← Finset.mul_sum]; congr 1
          have htele : ∀ n : ℕ, M₀ ≤ n →
              ∑ m ∈ Finset.Ico M₀ n, (1 / ((m : ℝ) - 1 / 4) - 1 / ((m : ℝ) + 3 / 4)) =
                1 / ((M₀ : ℝ) - 1 / 4) - 1 / ((n : ℝ) - 1 / 4) := by
            intro n hn
            induction n, hn using Nat.le_induction with
            | base => simp
            | succ n hn ih => rw [Finset.sum_Ico_succ_top hn, ih]; push_cast; ring
          exact htele K hMK
      _ ≤ 1 / (12 * (M₀ : ℝ) - 3) := by
          have hKR : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_trans hM₀ hMK
          have hM₀R : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
          have hKpos : (0 : ℝ) ≤ 1 / ((K : ℝ) - 1 / 4) := div_nonneg zero_le_one (by linarith)
          have hstep : (1 / 12 : ℝ) * (1 / ((M₀ : ℝ) - 1 / 4) - 1 / ((K : ℝ) - 1 / 4)) ≤
              (1 / 12 : ℝ) * (1 / ((M₀ : ℝ) - 1 / 4)) := by linarith
          refine hstep.trans_eq ?_
          rw [one_div_mul_one_div]; congr 1; ring
  have htend_norm : Tendsto (fun K ↦ ‖S K - S M₀‖) atTop
      (𝓝 ‖(quadChar24 a b c).LFunction 1 - S M₀‖) := (htend.sub tendsto_const_nhds).norm
  exact le_of_tendsto htend_norm (Filter.eventually_atTop.mpr ⟨M₀, htail⟩)

/-- Computable rational partial sum $\sum_{n = 1}^{96} \chi(n) / n$ for `quadChar24 a b c`. -/
private def partialSum24Rat (a b c : Bool) : ℚ :=
  ((List.range 96).map fun k ↦ (quadChar24Sign a b c (k + 1) : ℚ) / ((k + 1 : ℕ) : ℚ)).sum

private lemma partialSum24Rat_cast (a b c : Bool) :
    ((partialSum24Rat a b c : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 96, (quadChar24Sign a b c n : ℂ) / (n : ℂ) := by
  have hlist : ∀ N : ℕ,
      (((List.range N).map fun k ↦
          (quadChar24Sign a b c (k + 1) : ℚ) / ((k + 1 : ℕ) : ℚ)).sum : ℂ) =
        ∑ n ∈ Finset.Icc 1 N, (quadChar24Sign a b c n : ℂ) / (n : ℂ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Rat.cast_add, ih,
        show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_comm]
      push_cast; rfl
  simpa only [partialSum24Rat, Complex.ofReal_ratCast] using hlist 96

private lemma re_quadChar24_LFunction_one_bounds {a b c : Bool}
    (hne : a ≠ false ∨ b ≠ false ∨ c ≠ false) {lo hi : ℚ}
    (hlo : lo ≤ partialSum24Rat a b c - 1 / 45)
    (hhi : partialSum24Rat a b c + 1 / 45 ≤ hi) :
    (lo : ℝ) ≤ ((quadChar24 a b c).LFunction 1).re ∧
      ((quadChar24 a b c).LFunction 1).re ≤ (hi : ℝ) := by
  have hnorm := norm_LFunction_one_sub_partialSum24_le hne (M₀ := 4) (by decide)
  rw [show 24 * 4 = 96 by decide, ← partialSum24Rat_cast] at hnorm
  have hre : |((quadChar24 a b c).LFunction 1).re - (partialSum24Rat a b c : ℝ)| ≤ 1 / 45 := by
    have h1 := Complex.abs_re_le_norm
      ((quadChar24 a b c).LFunction 1 - ((partialSum24Rat a b c : ℝ) : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    exact h1.trans (by norm_num at hnorm; exact hnorm)
  have hloR : (lo : ℝ) ≤ (partialSum24Rat a b c : ℝ) - 1 / 45 := by
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hlo
  have hhiR : (partialSum24Rat a b c : ℝ) + 1 / 45 ≤ (hi : ℝ) := by
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr hhi
  rw [abs_le] at hre
  exact ⟨by linarith, by linarith⟩

private lemma partialSum24Rat_eq (a b c : Bool) :
    partialSum24Rat a b c =
      (quadChar24Sign a b c 1 : ℚ) * (1 / 1 + 1 / 25 + 1 / 49 + 1 / 73) +
      (quadChar24Sign a b c 5 : ℚ) * (1 / 5 + 1 / 29 + 1 / 53 + 1 / 77) +
      (quadChar24Sign a b c 7 : ℚ) * (1 / 7 + 1 / 31 + 1 / 55 + 1 / 79) +
      (quadChar24Sign a b c 11 : ℚ) * (1 / 11 + 1 / 35 + 1 / 59 + 1 / 83) +
      (quadChar24Sign a b c 13 : ℚ) * (1 / 13 + 1 / 37 + 1 / 61 + 1 / 85) +
      (quadChar24Sign a b c 17 : ℚ) * (1 / 17 + 1 / 41 + 1 / 65 + 1 / 89) +
      (quadChar24Sign a b c 19 : ℚ) * (1 / 19 + 1 / 43 + 1 / 67 + 1 / 91) +
      (quadChar24Sign a b c 23 : ℚ) * (1 / 23 + 1 / 47 + 1 / 71 + 1 / 95) := by
  have hblock (m : ℕ) :
      ((List.range 24).map fun r ↦
          (quadChar24Sign a b c (24 * m + r + 1) : ℚ) / ((24 * m + r + 1 : ℕ) : ℚ)).sum =
        (quadChar24Sign a b c 1 : ℚ) / ((24 * m + 1 : ℕ) : ℚ) +
        (quadChar24Sign a b c 5 : ℚ) / ((24 * m + 5 : ℕ) : ℚ) +
        (quadChar24Sign a b c 7 : ℚ) / ((24 * m + 7 : ℕ) : ℚ) +
        (quadChar24Sign a b c 11 : ℚ) / ((24 * m + 11 : ℕ) : ℚ) +
        (quadChar24Sign a b c 13 : ℚ) / ((24 * m + 13 : ℕ) : ℚ) +
        (quadChar24Sign a b c 17 : ℚ) / ((24 * m + 17 : ℕ) : ℚ) +
        (quadChar24Sign a b c 19 : ℚ) / ((24 * m + 19 : ℕ) : ℚ) +
        (quadChar24Sign a b c 23 : ℚ) / ((24 * m + 23 : ℕ) : ℚ) := by
    have hper (r : ℕ) : quadChar24Sign a b c (24 * m + r + 1) = quadChar24Sign a b c (r + 1) := by
      rw [← quadChar24Sign_mod, show (24 * m + r + 1) % 24 = (r + 1) % 24 by omega,
        quadChar24Sign_mod]
    simp only [hper]
    have h24 : List.range 24 =
        [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23] := by
      decide
    rw [h24]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, quadChar24Sign,
      Nat.reduceAdd, Nat.reduceMod, Int.cast_zero, zero_div, add_zero, zero_add]
    ring
  have h96 : List.range 96 =
      List.range 24 ++ (List.range 24).map (24 + ·) ++
        (List.range 24).map (48 + ·) ++ (List.range 24).map (72 + ·) := by
    decide
  rw [partialSum24Rat, h96]
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
  have h0 := hblock 0
  have h1 := hblock 1
  have h2 := hblock 2
  have h3 := hblock 3
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul] at h0 h1 h2 h3
  rw [h0, h1, h2, h3]
  norm_num
  ring

private lemma quadChar24_rat_brackets :
    (877 / 1000 ≤ partialSum24Rat false false true - 1 / 45 ∧
      partialSum24Rat false false true + 1 / 45 ≤ 923 / 1000) ∧
    (359 / 500 ≤ partialSum24Rat false true false - 1 / 45 ∧
      partialSum24Rat false true false + 1 / 45 ≤ 763 / 1000) ∧
    (913 / 1000 ≤ partialSum24Rat false true true - 1 / 45 ∧
      partialSum24Rat false true true + 1 / 45 ≤ 479 / 500) ∧
    (507 / 500 ≤ partialSum24Rat true false false - 1 / 45 ∧
      partialSum24Rat true false false + 1 / 45 ≤ 53 / 50) ∧
    (737 / 1000 ≤ partialSum24Rat true false true - 1 / 45 ∧
      partialSum24Rat true false true + 1 / 45 ≤ 783 / 1000) ∧
    (101 / 125 ≤ partialSum24Rat true true false - 1 / 45 ∧
      partialSum24Rat true true false + 1 / 45 ≤ 853 / 1000) ∧
    (1239 / 1000 ≤ partialSum24Rat true true true - 1 / 45 ∧
      partialSum24Rat true true true + 1 / 45 ≤ 321 / 250) := by
  set s1 : ℚ := 1 / 1 + 1 / 25 + 1 / 49 + 1 / 73
  set s5 : ℚ := 1 / 5 + 1 / 29 + 1 / 53 + 1 / 77
  set s7 : ℚ := 1 / 7 + 1 / 31 + 1 / 55 + 1 / 79
  set s11 : ℚ := 1 / 11 + 1 / 35 + 1 / 59 + 1 / 83
  set s13 : ℚ := 1 / 13 + 1 / 37 + 1 / 61 + 1 / 85
  set s17 : ℚ := 1 / 17 + 1 / 41 + 1 / 65 + 1 / 89
  set s19 : ℚ := 1 / 19 + 1 / 43 + 1 / 67 + 1 / 91
  set s23 : ℚ := 1 / 23 + 1 / 47 + 1 / 71 + 1 / 95
  have hs1 : (1074106 / 1000000 : ℚ) ≤ s1 ∧ s1 ≤ 1074107 / 1000000 := by norm_num [s1]
  have hs5 : (266337 / 1000000 : ℚ) ≤ s5 ∧ s5 ≤ 266338 / 1000000 := by norm_num [s5]
  have hs7 : (205955 / 1000000 : ℚ) ≤ s7 ∧ s7 ≤ 205956 / 1000000 := by norm_num [s7]
  have hs11 : (148477 / 1000000 : ℚ) ≤ s11 ∧ s11 ≤ 148478 / 1000000 := by norm_num [s11]
  have hs13 : (132108 / 1000000 : ℚ) ≤ s13 ∧ s13 ≤ 132109 / 1000000 := by norm_num [s13]
  have hs17 : (109834 / 1000000 : ℚ) ≤ s17 ∧ s17 ≤ 109835 / 1000000 := by norm_num [s17]
  have hs19 : (101801 / 1000000 : ℚ) ≤ s19 ∧ s19 ≤ 101802 / 1000000 := by norm_num [s19]
  have hs23 : (89365 / 1000000 : ℚ) ≤ s23 ∧ s23 ≤ 89366 / 1000000 := by norm_num [s23]
  simp only [partialSum24Rat_eq, quadChar24Sign, Bool.xor_false, Bool.xor_true, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- Rigorous rational enclosures for $\mathrm{Re}\,L(1, \chi)$ across all $7$ nonprincipal
Dirichlet characters modulo $24$. -/
theorem quadChar24_LFunction_one_re_bounds :
    ((877 / 1000 : ℝ) ≤ ((quadChar24 false false true).LFunction 1).re ∧
      ((quadChar24 false false true).LFunction 1).re ≤ 923 / 1000) ∧
    ((359 / 500 : ℝ) ≤ ((quadChar24 false true false).LFunction 1).re ∧
      ((quadChar24 false true false).LFunction 1).re ≤ 763 / 1000) ∧
    ((913 / 1000 : ℝ) ≤ ((quadChar24 false true true).LFunction 1).re ∧
      ((quadChar24 false true true).LFunction 1).re ≤ 479 / 500) ∧
    ((507 / 500 : ℝ) ≤ ((quadChar24 true false false).LFunction 1).re ∧
      ((quadChar24 true false false).LFunction 1).re ≤ 53 / 50) ∧
    ((737 / 1000 : ℝ) ≤ ((quadChar24 true false true).LFunction 1).re ∧
      ((quadChar24 true false true).LFunction 1).re ≤ 783 / 1000) ∧
    ((101 / 125 : ℝ) ≤ ((quadChar24 true true false).LFunction 1).re ∧
      ((quadChar24 true true false).LFunction 1).re ≤ 853 / 1000) ∧
    ((1239 / 1000 : ℝ) ≤ ((quadChar24 true true true).LFunction 1).re ∧
      ((quadChar24 true true true).LFunction 1).re ≤ 321 / 250) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := quadChar24_rat_brackets
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      re_quadChar24_LFunction_one_bounds (by decide) h1.1 h1.2
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      re_quadChar24_LFunction_one_bounds (by decide) h2.1 h2.2
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      re_quadChar24_LFunction_one_bounds (by decide) h3.1 h3.2
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      re_quadChar24_LFunction_one_bounds (by decide) h4.1 h4.2
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      re_quadChar24_LFunction_one_bounds (by decide) h5.1 h5.2
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      re_quadChar24_LFunction_one_bounds (by decide) h6.1 h6.2
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using
      re_quadChar24_LFunction_one_bounds (by decide) h7.1 h7.2

/-- Strict inequality for the $q = 4$ overlapping-exponent erratum:
$L(1, \chi_{-3}^{\bmod 24}) L(1, \chi_{12}^{\bmod 24}) < L(1, \chi_{-4}^{\bmod 24})$. -/
theorem quadChar24_mod12_ratio_lt_one :
    ((quadChar24 false false true).LFunction 1).re *
        ((quadChar24 true false true).LFunction 1).re <
      ((quadChar24 true false false).LFunction 1).re := by
  obtain ⟨h1, _, _, h4, h5, _, _⟩ := quadChar24_LFunction_one_re_bounds
  nlinarith

/-- Strict inequality for the $q = 5$ overlapping-exponent erratum (with quantitative margin
$19 / 20$): the product of $L(1, \chi)$ over the three nontrivial characters modulo $24$ with
trivial mod-$3$ component is strictly less than $19 / 20$ times the product over the four
characters modulo $24$ with nontrivial mod-$3$ component. -/
theorem quadChar24_mod24_ratio_lt :
    ((quadChar24 false true false).LFunction 1).re *
        ((quadChar24 true false false).LFunction 1).re *
        ((quadChar24 true true false).LFunction 1).re <
      (19 / 20 : ℝ) *
        (((quadChar24 false false true).LFunction 1).re *
          ((quadChar24 false true true).LFunction 1).re *
          ((quadChar24 true false true).LFunction 1).re *
          ((quadChar24 true true true).LFunction 1).re) := by
  obtain ⟨⟨h1l, _⟩, ⟨h2l, h2u⟩, ⟨h3l, _⟩, ⟨h4l, h4u⟩, ⟨h5l, _⟩, ⟨h6l, h6u⟩, ⟨h7l, _⟩⟩ :=
    quadChar24_LFunction_one_re_bounds
  have hL : ((quadChar24 false true false).LFunction 1).re *
      ((quadChar24 true false false).LFunction 1).re *
      ((quadChar24 true true false).LFunction 1).re ≤
      (763 / 1000 : ℝ) * (53 / 50) * (853 / 1000) := by
    have h24 : ((quadChar24 false true false).LFunction 1).re *
        ((quadChar24 true false false).LFunction 1).re ≤ (763 / 1000 : ℝ) * (53 / 50) :=
      mul_le_mul h2u h4u (by linarith) (by norm_num)
    exact mul_le_mul h24 h6u (by linarith) (by norm_num)
  have hR : (877 / 1000 : ℝ) * (913 / 1000) * (737 / 1000) * (1239 / 1000) ≤
      ((quadChar24 false false true).LFunction 1).re *
        ((quadChar24 false true true).LFunction 1).re *
        ((quadChar24 true false true).LFunction 1).re *
        ((quadChar24 true true true).LFunction 1).re := by
    have h13 : (877 / 1000 : ℝ) * (913 / 1000) ≤
        ((quadChar24 false false true).LFunction 1).re *
          ((quadChar24 false true true).LFunction 1).re :=
      mul_le_mul h1l h3l (by norm_num) (by linarith)
    have h135 : (877 / 1000 : ℝ) * (913 / 1000) * (737 / 1000) ≤
        ((quadChar24 false false true).LFunction 1).re *
          ((quadChar24 false true true).LFunction 1).re *
          ((quadChar24 true false true).LFunction 1).re :=
      mul_le_mul h13 h5l (by norm_num) (by positivity)
    exact mul_le_mul h135 h7l (by norm_num) (by positivity)
  linarith

end Papers.arxiv_2403_02548

end
