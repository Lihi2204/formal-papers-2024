module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Choonkil
   Park, "Stability of additive-quadratic functional equation in modular space",
   arXiv:2406.15436 (v1), https://arxiv.org/abs/2406.15436. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15436.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hyers–Ulam Stability in Modular Spaces with the Fatou Property

Formalization of Section 2 (`Theorem 2.2`, `Corollary 2.3`, and `Corollary 2.4`) from
`arXiv:2406.15436v1` (*Stability of additive-quadratic functional equation in modular space*,
by Abderrahman Baza, Mohamed Rossafi, and Choonkil Park), proving generalized Hyers–Ulam stability
of the additive-quadratic functional equation in $\rho$-complete convex modular spaces satisfying
the Fatou property.

## Main declarations

- `Papers.arxiv_2406_15436.stability_fatou_left`: left dyadic approximation and uniqueness
  (Equation `(2.9)`).
- `Papers.arxiv_2406_15436.stability_fatou_right`: right dyadic approximation and uniqueness
  (Equation `(2.11)`).
- `Papers.arxiv_2406_15436.stability_fatou`: main Fatou-property stability theorem
  (`Theorem 2.2`, Equation `(2.4)`).
- `Papers.arxiv_2406_15436.stability_fatou_rpow`: power-norm stability corollary
  (`Corollary 2.3`, Equation `(2.12)`).
- `Papers.arxiv_2406_15436.stability_fatou_const`: classical constant-bound Ulam stability
  corollary (`Corollary 2.4`).

## Source correspondence

- Equations `(2.5)`, `(2.6)`, `(2.7)`, `(2.9)` (`main.tex:155-230`): realized via
  `stability_fatou_left` and its supporting left-dyadic lemmas.
- Equations `(2.10)`, `(2.11)` (`main.tex:232-309`): realized via `stability_fatou_right` and its
  supporting right-dyadic lemmas.
- `Theorem 2.2`, Equation `(2.4)` (`main.tex:128-325`): formalized as `stability_fatou`.
- `Corollary 2.3`, Equation `(2.12)` (`main.tex:327-352`): formalized as `stability_fatou_rpow`.
- `Corollary 2.4` (`main.tex:354-361`): formalized as `stability_fatou_const`.

## Formalization notes

- `stability_fatou_rpow` (`Corollary 2.3`) makes the normed-space structure on `X` and
  `ρ.HasFatouProperty` explicit, and `stability_fatou_const` (`Corollary 2.4`) makes
  `ρ.HasFatouProperty` and `0 < ε` explicit. See `Papers/arxiv_2406_15436/README.md`.
-/

public section

namespace Papers.arxiv_2406_15436

section Helpers

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

private lemma tendsto_fatouPhi_tail_zero {α : X × X → ℝ}
    (hsum : ∀ x y : X,
      Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y)))
    (x : X) :
    Filter.Tendsto
      (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * fatouPhi α ((2 : ℝ) ^ k • x) ((2 : ℝ) ^ k • x))
      Filter.atTop (nhds 0) := by
  let f : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • x)
  have hf : Summable f := hsum x x
  have hrewrite : ∀ k : ℕ, (1 / 2 : ℝ) ^ k * fatouPhi α ((2 : ℝ) ^ k • x) ((2 : ℝ) ^ k • x) =
      (∑' j : ℕ, f j) - ∑ j ∈ Finset.range k, f j := by
    intro k
    rw [fatouPhi_apply, ← tsum_mul_left, eq_sub_iff_add_eq', ← hf.sum_add_tsum_nat_add k]
    congr 1; refine tsum_congr fun j ↦ ?_
    dsimp only [f]; rw [smul_smul, ← pow_add, ← mul_assoc, ← pow_add]; ring_nf
  simp_rw [hrewrite]
  simpa using (tendsto_const_nhds (x := ∑' j : ℕ, f j)).sub hf.hasSum.tendsto_sum_nat

private lemma tendsto_fatouPsi_tail_zero {α : X × X → ℝ}
    (hsum : ∀ x y : X,
      Summable (fun j : ℕ ↦ (1 / 4 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y)))
    (z : X) :
    Filter.Tendsto
      (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k * fatouPsi α ((2 : ℝ) ^ k • z) ((2 : ℝ) ^ k • z))
      Filter.atTop (nhds 0) := by
  let f : ℕ → ℝ := fun j ↦ (1 / 4 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • z, (2 : ℝ) ^ j • z)
  have hf : Summable f := hsum z z
  have hrewrite : ∀ k : ℕ, (1 / 4 : ℝ) ^ k * fatouPsi α ((2 : ℝ) ^ k • z) ((2 : ℝ) ^ k • z) =
      (∑' j : ℕ, f j) - ∑ j ∈ Finset.range k, f j := by
    intro k
    rw [fatouPsi_apply, ← tsum_mul_left, eq_sub_iff_add_eq', ← hf.sum_add_tsum_nat_add k]
    congr 1; refine tsum_congr fun j ↦ ?_
    dsimp only [f]; rw [smul_smul, ← pow_add, ← mul_assoc, ← pow_add]; ring_nf
  simp_rw [hrewrite]
  simpa using (tendsto_const_nhds (x := ∑' j : ℕ, f j)).sub hf.hasSum.tendsto_sum_nat

omit [AddCommGroup X] [Module ℝ X] in
private lemma cauchy_of_partial_sum_bound (ρ : FunctionModular ℝ Y) {u : ℕ → ρ.space}
    {S : ℕ → ℝ} (hS : CauchySeq S)
    (hbound : ∀ m k : ℕ, ρ ((u (m + k) : Y) - (u m : Y)) ≤ ENNReal.ofReal (S (m + k) - S m)) :
    ρ.restrictSpace.IsCauchySeq u := by
  rw [ρ.isCauchySeq_restrictSpace_iff, ρ.isCauchySeq_iff_gt]
  intro ε hε
  obtain ⟨r, hrpos, hrlt⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      refine ⟨ε.toReal / 2, half_pos hpos, ?_⟩
      exact ((ENNReal.ofReal_lt_ofReal_iff hpos).2 (half_lt_self hpos)).trans_eq
        (ENNReal.ofReal_toReal htop)
  rcases Metric.cauchySeq_iff.1 hS r hrpos with ⟨N, hN⟩
  refine ⟨N, fun m hm n hmn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn.le
  have hdist : S (m + k) - S m < r := by
    have hd := hN (m + k) (hm.trans (Nat.le_add_right m k)) m hm
    rw [Real.dist_eq] at hd; exact lt_of_abs_lt hd
  exact (hbound m k).trans_lt (((ENNReal.ofReal_lt_ofReal_iff hrpos).2 hdist).trans hrlt)

private lemma five_term_convex_bound (ρ : FunctionModular ℝ Y) [ρ.IsConvex]
    (u₁ u₂ u₃ u₄ u₅ : Y) :
    ρ ((1 / 12 : ℝ) • u₁ + (1 / 12 : ℝ) • u₂ + (1 / 6 : ℝ) • u₃ +
        (1 / 6 : ℝ) • u₄ + (1 / 12 : ℝ) • u₅) ≤
      ENNReal.ofReal (1 / 12) * ρ u₁ + ENNReal.ofReal (1 / 12) * ρ u₂ +
        ENNReal.ofReal (1 / 6) * ρ u₃ + ENNReal.ofReal (1 / 6) * ρ u₄ +
        ENNReal.ofReal (1 / 12) * ρ u₅ := by
  let w : Fin 5 → ℝ := ![1 / 12, 1 / 12, 1 / 6, 1 / 6, 1 / 12]
  let u : Fin 5 → Y := ![u₁, u₂, u₃, u₄, u₅]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := fun i _ ↦ by fin_cases i <;> norm_num [w]
  have hsum : ∑ i ∈ Finset.univ, w i ≤ 1 := by simp [Fin.sum_univ_five, w]; norm_num
  simpa [Fin.sum_univ_five, w, u, add_assoc] using
    modular_map_sum_real_smul_le ρ Finset.univ hw hsum u

omit [Module ℝ X] in
private lemma addQuadDiff_eq_zero_of_approx (ρ : FunctionModular ℝ Y) [ρ.IsConvex]
    {u : X → X → ℕ → Y} {D : ℕ → Y} {H : X × X → ρ.space}
    (hlim : ∀ a b : X, ρ.Tendsto (u a b) Filter.atTop (H (a, b) : Y))
    (hD : Filter.Tendsto (fun n ↦ ρ (D n)) Filter.atTop (nhds 0)) {x y z w : X}
    (hcomb : ∀ n : ℕ, (1 / 12 : ℝ) • (addQuadDiff H x y z w : ρ.space).1 =
      (1 / 12 : ℝ) • ((H (x + y, z + w) : Y) - u (x + y) (z + w) n) +
      (1 / 12 : ℝ) • ((H (x - y, z - w) : Y) - u (x - y) (z - w) n) +
      (1 / 6 : ℝ) • (u x z n - (H (x, z) : Y)) +
      (1 / 6 : ℝ) • (u x w n - (H (x, w) : Y)) + (1 / 12 : ℝ) • D n) :
    addQuadDiff H x y z w = 0 := by
  have hsub :
      ∀ a b : X, Filter.Tendsto (fun n ↦ ρ ((H (a, b) : Y) - u a b n)) Filter.atTop (nhds 0) :=
    fun a b ↦ by simpa [ρ.map_sub_rev, FunctionModular.tendsto_iff] using hlim a b
  have hrhs : Filter.Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (1 / 12) * ρ ((H (x + y, z + w) : Y) - u (x + y) (z + w) n) +
      ENNReal.ofReal (1 / 12) * ρ ((H (x - y, z - w) : Y) - u (x - y) (z - w) n) +
      ENNReal.ofReal (1 / 6) * ρ (u x z n - (H (x, z) : Y)) +
      ENNReal.ofReal (1 / 6) * ρ (u x w n - (H (x, w) : Y)) +
      ENNReal.ofReal (1 / 12) * ρ (D n)) Filter.atTop (nhds 0) := by
    have ht1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / 12))
      (hsub (x + y) (z + w)) (Or.inr ENNReal.ofReal_ne_top)
    have ht2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / 12))
      (hsub (x - y) (z - w)) (Or.inr ENNReal.ofReal_ne_top)
    have ht3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / 6))
      (hlim x z) (Or.inr ENNReal.ofReal_ne_top)
    have ht4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / 6))
      (hlim x w) (Or.inr ENNReal.ofReal_ne_top)
    have ht5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 / 12))
      hD (Or.inr ENNReal.ofReal_ne_top)
    simpa [FunctionModular.tendsto_iff] using (((ht1.add ht2).add ht3).add ht4).add ht5
  have hzero_smul : ρ ((1 / 12 : ℝ) • (addQuadDiff H x y z w : ρ.space).1) = 0 :=
    nonpos_iff_eq_zero.1
      (ge_of_tendsto' hrhs fun n ↦ (hcomb n) ▸ five_term_convex_bound ρ _ _ _ _ _)
  have hvec0 : (1 / 12 : ℝ) • (addQuadDiff H x y z w : ρ.space).1 = 0 :=
    (ρ.map_eq_zero_iff _).1 hzero_smul
  exact Subtype.ext ((smul_eq_zero.1 hvec0).resolve_left (by norm_num))

omit [AddCommGroup X] [Module ℝ X] in
private lemma eq_of_dyadic_scale_bound (ρ : FunctionModular ℝ Y) [ρ.IsConvex]
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {A B φ : X × X → ρ.space} {p : ℕ → X × X} {bA bB : ℕ → ℝ}
    (hbA : ∀ k, 0 ≤ bA k) (hbB : ∀ k, 0 ≤ bB k)
    (hlim : Filter.Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * s ^ k * (bA k + bB k)) Filter.atTop (nhds 0))
    (x z : X)
    (hA : ∀ k : ℕ, (A (p k) : Y) = (s⁻¹) ^ k • (A (x, z) : Y))
    (hB : ∀ k : ℕ, (B (p k) : Y) = (s⁻¹) ^ k • (B (x, z) : Y))
    (hbndA : ∀ k : ℕ, ρ ((A (p k) : Y) - (φ (p k) : Y)) ≤ ENNReal.ofReal (bA k))
    (hbndB : ∀ k : ℕ, ρ ((φ (p k) : Y) - (B (p k) : Y)) ≤ ENNReal.ofReal (bB k)) :
    A (x, z) = B (x, z) := by
  have hrhs : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * s ^ k * (bA k + bB k)))
      Filter.atTop (nhds 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hlim
  have hhalf_zero : ρ ((1 / 2 : ℝ) • ((A (x, z) : Y) - (B (x, z) : Y))) = 0 := by
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' hrhs fun k ↦ ?_)
    have hcancel : ∀ v : Y, (s ^ k) • ((s⁻¹) ^ k • v) = v := fun v ↦ by
      rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hs0.ne', one_pow, one_smul]
    have hsplit : (1 / 2 : ℝ) • ((A (x, z) : Y) - (B (x, z) : Y)) =
        (1 / 2 : ℝ) • ((s ^ k) • ((A (p k) : Y) - (φ (p k) : Y))) +
        (1 / 2 : ℝ) • ((s ^ k) • ((φ (p k) : Y) - (B (p k) : Y))) := by
      rw [hA k, hB k]; simp only [smul_sub, hcancel]; module
    have habs : |s ^ k| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hs0.le k)]; exact pow_le_one₀ hs0.le hs1
    have h1 := modular_map_smul_le ρ habs ((A (p k) : Y) - (φ (p k) : Y))
    have h2 := modular_map_smul_le ρ habs ((φ (p k) : Y) - (B (p k) : Y))
    rw [abs_of_nonneg (pow_nonneg hs0.le k)] at h1 h2
    rw [hsplit]
    calc
      ρ ((1 / 2 : ℝ) • ((s ^ k) • ((A (p k) : Y) - (φ (p k) : Y))) +
          (1 / 2 : ℝ) • ((s ^ k) • ((φ (p k) : Y) - (B (p k) : Y)))) ≤
          ENNReal.ofReal (1 / 2) * ρ ((s ^ k) • ((A (p k) : Y) - (φ (p k) : Y))) +
          ENNReal.ofReal (1 / 2) * ρ ((s ^ k) • ((φ (p k) : Y) - (B (p k) : Y))) :=
        ρ.map_real_smul_add_le_convex (by norm_num) (by norm_num) (by norm_num) _ _
      _ ≤ ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (s ^ k) * ENNReal.ofReal (bA k)) +
            ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (s ^ k) * ENNReal.ofReal (bB k)) := by
        gcongr
        · exact h1.trans (mul_le_mul_right (hbndA k) _)
        · exact h2.trans (mul_le_mul_right (hbndB k) _)
      _ = ENNReal.ofReal ((1 / 2 : ℝ) * s ^ k * (bA k + bB k)) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hs0.le k), ← ENNReal.ofReal_mul (pow_nonneg hs0.le k),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add
            (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hs0.le k) (hbA k)))
            (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hs0.le k) (hbB k)))]
        congr 1; ring
  have hvec0 : (1 / 2 : ℝ) • ((A (x, z) : Y) - (B (x, z) : Y)) = 0 :=
    (ρ.map_eq_zero_iff _).1 hhalf_zero
  exact Subtype.ext (sub_eq_zero.1 ((smul_eq_zero.1 hvec0).resolve_left (by norm_num)))

end Helpers

section LeftFatou

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

private lemma left_pow_bound {ρ : FunctionModular ℝ Y} [ρ.IsConvex] {α : X × X → ℝ}
    (hα_nonneg : ∀ p : X × X, 0 ≤ α p)
    {φ : X × X → ρ.space} (hφ0z : ∀ z : X, φ (0, z) = 0) (hφx0 : ∀ x : X, φ (x, 0) = 0)
    (hφ_bound : ∀ x y z w : X,
      ρ (addQuadDiff φ x y z w : ρ.space) ≤ ENNReal.ofReal (α (x, y) * α (z, w)))
    (k : ℕ) (x z : X) :
    ρ (((1 / 2 : ℝ) ^ k) • (φ (((2 : ℝ) ^ k) • x, z) : Y) - (φ (x, z) : Y)) ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range k,
        (1 / 2 : ℝ) ^ (j + 1) * α (((2 : ℝ) ^ j) • x, ((2 : ℝ) ^ j) • x)) * α (z, 0)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    let u₁ : Y := ((1 / 2 : ℝ) ^ k) • (φ (((2 : ℝ) ^ k) • ((2 : ℝ) • x), z) : Y) -
      (φ ((2 : ℝ) • x, z) : Y)
    let u₂ : Y := (φ ((2 : ℝ) • x, z) : Y) - (2 : ℝ) • (φ (x, z) : Y)
    have hsplit : ((1 / 2 : ℝ) ^ (k + 1)) • (φ (((2 : ℝ) ^ (k + 1)) • x, z) : Y) - (φ (x, z) : Y) =
        (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂ := by
      dsimp only [u₁, u₂]; rw [pow_succ', mul_smul, pow_succ, mul_smul]; module
    have hstep : ρ u₂ ≤ ENNReal.ofReal (α (x, x) * α (z, 0)) := by
      have hdiff : addQuadDiff φ x x z 0 = φ ((2 : ℝ) • x, z) - (2 : ℝ) • φ (x, z) := by
        simp [addQuadDiff_apply, ← two_smul ℝ x, hφ0z, hφx0]
      have h := hφ_bound x x z 0
      rw [hdiff, Submodule.coe_sub, Submodule.coe_smul] at h; exact h
    rw [hsplit]
    have hnonneg1 : 0 ≤ (∑ j ∈ Finset.range k,
        (1 / 2 : ℝ) ^ (j + 1) *
          α (((2 : ℝ) ^ j) • ((2 : ℝ) • x), ((2 : ℝ) ^ j) • ((2 : ℝ) • x))) * α (z, 0) :=
      mul_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hα_nonneg _))
        (hα_nonneg _)
    calc
      ρ ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • u₂) ≤
          ENNReal.ofReal (1 / 2) * ρ u₁ + ENNReal.ofReal (1 / 2) * ρ u₂ :=
        ρ.map_real_smul_add_le_convex (by norm_num) (by norm_num) (by norm_num) u₁ u₂
      _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((∑ j ∈ Finset.range k,
            (1 / 2 : ℝ) ^ (j + 1) *
              α (((2 : ℝ) ^ j) • ((2 : ℝ) • x), ((2 : ℝ) ^ j) • ((2 : ℝ) • x))) * α (z, 0)) +
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (α (x, x) * α (z, 0)) := by
        gcongr; exact ih ((2 : ℝ) • x)
      _ = ENNReal.ofReal ((∑ j ∈ Finset.range (k + 1),
            (1 / 2 : ℝ) ^ (j + 1) * α (((2 : ℝ) ^ j) • x, ((2 : ℝ) ^ j) • x)) * α (z, 0)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hnonneg1)
            (mul_nonneg (by norm_num) (mul_nonneg (hα_nonneg _) (hα_nonneg _)))]
        congr 1
        rw [Finset.sum_range_succ', ← mul_assoc (1 / 2 : ℝ), Finset.mul_sum]
        have hshift :
            (∑ j ∈ Finset.range k,
              (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (j + 1) *
                α (((2 : ℝ) ^ j) • ((2 : ℝ) • x), ((2 : ℝ) ^ j) • ((2 : ℝ) • x)))) =
              ∑ j ∈ Finset.range k,
                (1 / 2 : ℝ) ^ (j + 1 + 1) *
                  α (((2 : ℝ) ^ (j + 1)) • x, ((2 : ℝ) ^ (j + 1)) • x) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, ← pow_succ, pow_succ' (1 / 2 : ℝ) (j + 1), mul_assoc]
        simp_rw [hshift]; rw [add_mul]; simp [pow_one]; ring

end LeftFatou

/-- Left dyadic approximation and uniqueness for the additive-quadratic functional equation in a
`ρ`-complete convex modular space satisfying the Fatou property (Equation `(2.9)`). -/
theorem stability_fatou_left {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex]
    (hComp : ρ.IsCompleteSpace) (hFatou : ρ.HasFatouProperty)
    {α : X × X → ℝ} (hα_nonneg : ∀ p : X × X, 0 ≤ α p)
    (hα_sum : ∀ x y : X,
      Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y)))
    {φ : X × X → ρ.space} (hφ0z : ∀ z : X, φ (0, z) = 0) (hφx0 : ∀ x : X, φ (x, 0) = 0)
    (hφ_bound : ∀ x y z w : X,
      ρ (addQuadDiff φ x y z w : ρ.space) ≤ ENNReal.ofReal (α (x, y) * α (z, w))) :
    ∃! A : X × X → ρ.space, IsAdditiveQuadratic A ∧
      ∀ x z : X, ρ ((φ (x, z) : Y) - (A (x, z) : Y)) ≤
        ENNReal.ofReal (fatouPhi α x x * α (z, 0)) := by
  have hex : ∀ p : X × X, ∃ a : ρ.space,
      ρ.restrictSpace.Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) • φ (((2 : ℝ) ^ n) • p.1, p.2))
        Filter.atTop a := by
    rintro ⟨x, z⟩; dsimp only
    let f : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ (j + 1) * α (((2 : ℝ) ^ j) • x, ((2 : ℝ) ^ j) • x)
    have hS : CauchySeq (fun n ↦ (∑ j ∈ Finset.range n, f j) * α (z, 0)) :=
      ((hα_sum x x).hasSum.tendsto_sum_nat.mul_const (α (z, 0))).cauchySeq
    refine (ρ.isCompleteSpace_iff_subtype.1 hComp) _ (cauchy_of_partial_sum_bound ρ hS fun m k ↦ ?_)
    have hsplit : ((((1 / 2 : ℝ) ^ (m + k)) • φ (((2 : ℝ) ^ (m + k)) • x, z) : ρ.space) : Y) -
          ((((1 / 2 : ℝ) ^ m) • φ (((2 : ℝ) ^ m) • x, z) : ρ.space) : Y) =
        ((1 / 2 : ℝ) ^ m) • (((1 / 2 : ℝ) ^ k) • (φ (((2 : ℝ) ^ k) • (((2 : ℝ) ^ m) • x), z) : Y) -
          (φ (((2 : ℝ) ^ m) • x, z) : Y)) := by
      rw [Submodule.coe_smul, Submodule.coe_smul, pow_add, add_comm m k, pow_add,
        mul_smul, mul_smul, smul_sub]
    rw [hsplit]
    have habs : |(1 / 2 : ℝ) ^ m| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have hsmul := modular_map_smul_le ρ habs
      (((1 / 2 : ℝ) ^ k) • (φ (((2 : ℝ) ^ k) • (((2 : ℝ) ^ m) • x), z) : Y) -
        (φ (((2 : ℝ) ^ m) • x, z) : Y))
    rw [abs_of_nonneg (by positivity)] at hsmul
    refine hsmul.trans ((mul_le_mul_right
      (left_pow_bound hα_nonneg hφ0z hφx0 hφ_bound k _ z) _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [f]
    rw [Finset.sum_range_add, add_mul, add_sub_cancel_left, ← mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← pow_add, ← mul_assoc, ← pow_add]; ring_nf
  choose A hAlim using hex
  have hA_eq : IsAddQuadEq A := by
    rw [isAddQuadEq_iff]
    refine ⟨fun z ↦ ?_, fun x ↦ ?_, fun x y z w ↦ ?_⟩
    · have h0 : ρ.restrictSpace.Tendsto (fun _ : ℕ ↦ (0 : ρ.space)) Filter.atTop (A (0, z)) := by
        rw [ρ.tendsto_restrictSpace_iff]; simpa [hφ0z] using hAlim (0, z)
      exact ρ.restrictSpace.tendsto_unique h0 (ρ.restrictSpace.tendsto_const Filter.atTop 0)
    · have h0 : ρ.restrictSpace.Tendsto (fun _ : ℕ ↦ (0 : ρ.space)) Filter.atTop (A (x, 0)) := by
        rw [ρ.tendsto_restrictSpace_iff]; simpa [hφx0] using hAlim (x, 0)
      exact ρ.restrictSpace.tendsto_unique h0 (ρ.restrictSpace.tendsto_const Filter.atTop 0)
    · let u : X → X → ℕ → Y := fun a b n ↦ ((1 / 2 : ℝ) ^ n) • (φ (((2 : ℝ) ^ n) • a, b) : Y)
      let D : ℕ → Y := fun n ↦
        ((1 / 2 : ℝ) ^ n) • (addQuadDiff φ (((2 : ℝ) ^ n) • x) (((2 : ℝ) ^ n) • y) z w : ρ.space).1
      have hD : Filter.Tendsto (fun n ↦ ρ (D n)) Filter.atTop (nhds 0) := by
        have hreal0 : Filter.Tendsto
            (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * α (((2 : ℝ) ^ n) • x, ((2 : ℝ) ^ n) • y) * α (z, w))
            Filter.atTop (nhds 0) := by
          have hmul := ((hα_sum x y).tendsto_atTop_zero.const_mul (2 : ℝ)).mul_const (α (z, w))
          rw [mul_zero, zero_mul] at hmul; convert hmul using 1; ext n; rw [pow_succ']; ring
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal0)
          (fun _ ↦ bot_le) fun n ↦ ?_
        have habs : |(1 / 2 : ℝ) ^ n| ≤ 1 := by
          rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
        have hsmul := modular_map_smul_le ρ habs
          (addQuadDiff φ (((2 : ℝ) ^ n) • x) (((2 : ℝ) ^ n) • y) z w : ρ.space).1
        rw [abs_of_nonneg (by positivity)] at hsmul
        refine hsmul.trans ((mul_le_mul_right (hφ_bound _ _ _ _) _).trans_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, one_div, inv_pow]
      refine addQuadDiff_eq_zero_of_approx ρ (fun a b ↦ hAlim (a, b)) hD fun n ↦ ?_
      dsimp only [u, D]
      simp only [addQuadDiff_apply, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
        smul_add, smul_sub]
      module
  have hA_bound : ∀ x z : X, ρ ((φ (x, z) : Y) - (A (x, z) : Y)) ≤
      ENNReal.ofReal (fatouPhi α x x * α (z, 0)) := by
    intro x z
    let u : ℕ → Y := fun n ↦ ((1 / 2 : ℝ) ^ n) • (φ (((2 : ℝ) ^ n) • x, z) : Y) - (φ (x, z) : Y)
    have hlim : ρ.Tendsto u Filter.atTop ((A (x, z) : Y) - (φ (x, z) : Y)) := by
      have h1 :=
        ρ.tendsto_add_const (ρ.tendsto_restrictSpace_iff.1 (hAlim (x, z))) (-(φ (x, z) : Y))
      simpa [u, sub_eq_add_neg] using h1
    rw [ρ.map_sub_rev]
    refine hFatou.le_of_eventually_le
      (fun n ↦ ρ.space.sub_mem (ρ.space.smul_mem _ (φ _).2) (φ _).2)
      (ρ.space.sub_mem (A _).2 (φ _).2) hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    refine (left_pow_bound hα_nonneg hφ0z hφx0 hφ_bound n x z).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (hα_nonneg _)
    rw [fatouPhi_apply]
    exact (hα_sum x x).sum_le_tsum (Finset.range n) fun j _ ↦
      mul_nonneg (by positivity) (hα_nonneg _)
  refine ⟨A, ⟨hA_eq.isAdditiveQuadratic, hA_bound⟩, fun B ⟨hB_aq, hB_bound⟩ ↦ ?_⟩
  funext ⟨x, z⟩
  refine (eq_of_dyadic_scale_bound ρ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    (fun k ↦ mul_nonneg (fatouPhi_nonneg hα_nonneg _ _) (hα_nonneg _))
    (fun k ↦ mul_nonneg (fatouPhi_nonneg hα_nonneg _ _) (hα_nonneg _)) ?_ x z
    (fun k ↦ by
      simpa [Submodule.coe_smul] using
        congrArg Subtype.val (hA_eq.isAdditiveQuadratic.map_pow_two_smul_left k x z))
    (fun k ↦ by
      simpa [Submodule.coe_smul] using congrArg Subtype.val (hB_aq.map_pow_two_smul_left k x z))
    (fun k ↦ by rw [ρ.map_sub_rev]; exact hA_bound (((2 : ℝ) ^ k) • x) z)
    (fun k ↦ hB_bound (((2 : ℝ) ^ k) • x) z)).symm
  have hreal0 := (tendsto_fatouPhi_tail_zero hα_sum x).mul_const (α (z, 0))
  rw [zero_mul] at hreal0; convert hreal0 using 1; ext k; ring

section RightFatou

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

private lemma right_pow_bound {ρ : FunctionModular ℝ Y} [ρ.IsConvex] {α : X × X → ℝ}
    (hα_nonneg : ∀ p : X × X, 0 ≤ α p)
    {φ : X × X → ρ.space} (hφx0 : ∀ x : X, φ (x, 0) = 0)
    (hφ_bound : ∀ x y z w : X,
      ρ (addQuadDiff φ x y z w : ρ.space) ≤ ENNReal.ofReal (α (x, y) * α (z, w)))
    (k : ℕ) (x z : X) :
    ρ (((1 / 4 : ℝ) ^ k) • (φ (x, ((2 : ℝ) ^ k) • z) : Y) - (φ (x, z) : Y)) ≤
      ENNReal.ofReal ((∑ j ∈ Finset.range k,
        (1 / 4 : ℝ) ^ (j + 1) * α (((2 : ℝ) ^ j) • z, ((2 : ℝ) ^ j) • z)) * α (x, 0)) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    let u₁ : Y := ((1 / 4 : ℝ) ^ k) • (φ (x, ((2 : ℝ) ^ k) • ((2 : ℝ) • z)) : Y) -
      (φ (x, (2 : ℝ) • z) : Y)
    let u₂ : Y := (φ (x, (2 : ℝ) • z) : Y) - (4 : ℝ) • (φ (x, z) : Y)
    have hsplit : ((1 / 4 : ℝ) ^ (k + 1)) • (φ (x, ((2 : ℝ) ^ (k + 1)) • z) : Y) - (φ (x, z) : Y) =
        (1 / 4 : ℝ) • u₁ + (1 / 4 : ℝ) • u₂ := by
      dsimp only [u₁, u₂]; rw [pow_succ', mul_smul, pow_succ, mul_smul]; module
    have hstep : ρ u₂ ≤ ENNReal.ofReal (α (z, z) * α (x, 0)) := by
      have hdiff : addQuadDiff φ x 0 z z = φ (x, (2 : ℝ) • z) - (4 : ℝ) • φ (x, z) := by
        simp only [addQuadDiff_apply, add_zero, sub_zero, sub_self, hφx0]
        rw [← two_smul ℝ z]; module
      have h := hφ_bound x 0 z z
      rw [hdiff, Submodule.coe_sub, Submodule.coe_smul, mul_comm (α (x, 0))] at h; exact h
    rw [hsplit]
    have hnonneg1 : 0 ≤ (∑ j ∈ Finset.range k,
        (1 / 4 : ℝ) ^ (j + 1) *
          α (((2 : ℝ) ^ j) • ((2 : ℝ) • z), ((2 : ℝ) ^ j) • ((2 : ℝ) • z))) * α (x, 0) :=
      mul_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (hα_nonneg _))
        (hα_nonneg _)
    calc
      ρ ((1 / 4 : ℝ) • u₁ + (1 / 4 : ℝ) • u₂) ≤
          ENNReal.ofReal (1 / 4) * ρ u₁ + ENNReal.ofReal (1 / 4) * ρ u₂ :=
        ρ.real_smul_add_le_convex_of_add_le_one (by norm_num) (by norm_num) (by norm_num) u₁ u₂
      _ ≤ ENNReal.ofReal (1 / 4) * ENNReal.ofReal ((∑ j ∈ Finset.range k,
            (1 / 4 : ℝ) ^ (j + 1) *
              α (((2 : ℝ) ^ j) • ((2 : ℝ) • z), ((2 : ℝ) ^ j) • ((2 : ℝ) • z))) * α (x, 0)) +
          ENNReal.ofReal (1 / 4) * ENNReal.ofReal (α (z, z) * α (x, 0)) := by
        gcongr; exact ih ((2 : ℝ) • z)
      _ = ENNReal.ofReal ((∑ j ∈ Finset.range (k + 1),
            (1 / 4 : ℝ) ^ (j + 1) * α (((2 : ℝ) ^ j) • z, ((2 : ℝ) ^ j) • z)) * α (x, 0)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hnonneg1)
            (mul_nonneg (by norm_num) (mul_nonneg (hα_nonneg _) (hα_nonneg _)))]
        congr 1
        rw [Finset.sum_range_succ', ← mul_assoc (1 / 4 : ℝ), Finset.mul_sum]
        have hshift :
            (∑ j ∈ Finset.range k,
              (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (j + 1) *
                α (((2 : ℝ) ^ j) • ((2 : ℝ) • z), ((2 : ℝ) ^ j) • ((2 : ℝ) • z)))) =
              ∑ j ∈ Finset.range k,
                (1 / 4 : ℝ) ^ (j + 1 + 1) *
                  α (((2 : ℝ) ^ (j + 1)) • z, ((2 : ℝ) ^ (j + 1)) • z) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_smul, ← pow_succ, pow_succ' (1 / 4 : ℝ) (j + 1), mul_assoc]
        simp_rw [hshift]; rw [add_mul]; simp [pow_one]; ring

end RightFatou

/-- Right dyadic approximation and uniqueness for the additive-quadratic functional equation in a
`ρ`-complete convex modular space satisfying the Fatou property (Equation `(2.11)`). -/
theorem stability_fatou_right {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex]
    (hComp : ρ.IsCompleteSpace) (hFatou : ρ.HasFatouProperty)
    {α : X × X → ℝ} (hα_nonneg : ∀ p : X × X, 0 ≤ α p)
    (hα_sum : ∀ x y : X,
      Summable (fun j : ℕ ↦ (1 / 4 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y)))
    {φ : X × X → ρ.space} (hφ0z : ∀ z : X, φ (0, z) = 0) (hφx0 : ∀ x : X, φ (x, 0) = 0)
    (hφ_bound : ∀ x y z w : X,
      ρ (addQuadDiff φ x y z w : ρ.space) ≤ ENNReal.ofReal (α (x, y) * α (z, w))) :
    ∃! C : X × X → ρ.space, IsAdditiveQuadratic C ∧
      ∀ x z : X, ρ ((φ (x, z) : Y) - (C (x, z) : Y)) ≤
        ENNReal.ofReal (fatouPsi α z z * α (x, 0)) := by
  have hex : ∀ p : X × X, ∃ c : ρ.space,
      ρ.restrictSpace.Tendsto (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ n) • φ (p.1, ((2 : ℝ) ^ n) • p.2))
        Filter.atTop c := by
    rintro ⟨x, z⟩; dsimp only
    let f : ℕ → ℝ := fun j ↦ (1 / 4 : ℝ) ^ (j + 1) * α (((2 : ℝ) ^ j) • z, ((2 : ℝ) ^ j) • z)
    have hS : CauchySeq (fun n ↦ (∑ j ∈ Finset.range n, f j) * α (x, 0)) :=
      ((hα_sum z z).hasSum.tendsto_sum_nat.mul_const (α (x, 0))).cauchySeq
    refine (ρ.isCompleteSpace_iff_subtype.1 hComp) _ (cauchy_of_partial_sum_bound ρ hS fun m k ↦ ?_)
    have hsplit : ((((1 / 4 : ℝ) ^ (m + k)) • φ (x, ((2 : ℝ) ^ (m + k)) • z) : ρ.space) : Y) -
          ((((1 / 4 : ℝ) ^ m) • φ (x, ((2 : ℝ) ^ m) • z) : ρ.space) : Y) =
        ((1 / 4 : ℝ) ^ m) • (((1 / 4 : ℝ) ^ k) • (φ (x, ((2 : ℝ) ^ k) • (((2 : ℝ) ^ m) • z)) : Y) -
          (φ (x, ((2 : ℝ) ^ m) • z) : Y)) := by
      rw [Submodule.coe_smul, Submodule.coe_smul, pow_add, add_comm m k, pow_add,
        mul_smul, mul_smul, smul_sub]
    rw [hsplit]
    have habs : |(1 / 4 : ℝ) ^ m| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
    have hsmul := modular_map_smul_le ρ habs
      (((1 / 4 : ℝ) ^ k) • (φ (x, ((2 : ℝ) ^ k) • (((2 : ℝ) ^ m) • z)) : Y) -
        (φ (x, ((2 : ℝ) ^ m) • z) : Y))
    rw [abs_of_nonneg (by positivity)] at hsmul
    refine hsmul.trans ((mul_le_mul_right
      (right_pow_bound hα_nonneg hφx0 hφ_bound k x _) _).trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; dsimp only [f]
    rw [Finset.sum_range_add, add_mul, add_sub_cancel_left, ← mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, ← pow_add, ← mul_assoc, ← pow_add]; ring_nf
  choose C hClim using hex
  have hC_eq : IsAddQuadEq C := by
    rw [isAddQuadEq_iff]
    refine ⟨fun z ↦ ?_, fun x ↦ ?_, fun x y z w ↦ ?_⟩
    · have h0 : ρ.restrictSpace.Tendsto (fun _ : ℕ ↦ (0 : ρ.space)) Filter.atTop (C (0, z)) := by
        rw [ρ.tendsto_restrictSpace_iff]; simpa [hφ0z] using hClim (0, z)
      exact ρ.restrictSpace.tendsto_unique h0 (ρ.restrictSpace.tendsto_const Filter.atTop 0)
    · have h0 : ρ.restrictSpace.Tendsto (fun _ : ℕ ↦ (0 : ρ.space)) Filter.atTop (C (x, 0)) := by
        rw [ρ.tendsto_restrictSpace_iff]; simpa [hφx0] using hClim (x, 0)
      exact ρ.restrictSpace.tendsto_unique h0 (ρ.restrictSpace.tendsto_const Filter.atTop 0)
    · let u : X → X → ℕ → Y := fun a b n ↦ ((1 / 4 : ℝ) ^ n) • (φ (a, ((2 : ℝ) ^ n) • b) : Y)
      let D : ℕ → Y := fun n ↦
        ((1 / 4 : ℝ) ^ n) • (addQuadDiff φ x y (((2 : ℝ) ^ n) • z) (((2 : ℝ) ^ n) • w) : ρ.space).1
      have hD : Filter.Tendsto (fun n ↦ ρ (D n)) Filter.atTop (nhds 0) := by
        have hreal0 : Filter.Tendsto
            (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * α (x, y) * α (((2 : ℝ) ^ n) • z, ((2 : ℝ) ^ n) • w))
            Filter.atTop (nhds 0) := by
          have hmul := (hα_sum z w).tendsto_atTop_zero.const_mul (4 * α (x, y))
          rw [mul_zero] at hmul; convert hmul using 1; ext n; rw [pow_succ']; ring
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hreal0)
          (fun _ ↦ bot_le) fun n ↦ ?_
        have habs : |(1 / 4 : ℝ) ^ n| ≤ 1 := by
          rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
        have hsmul := modular_map_smul_le ρ habs
          (addQuadDiff φ x y (((2 : ℝ) ^ n) • z) (((2 : ℝ) ^ n) • w) : ρ.space).1
        rw [abs_of_nonneg (by positivity)] at hsmul
        refine hsmul.trans ((mul_le_mul_right (hφ_bound _ _ _ _) _).trans_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, one_div, inv_pow]
      refine addQuadDiff_eq_zero_of_approx ρ (fun a b ↦ hClim (a, b)) hD fun n ↦ ?_
      dsimp only [u, D]
      simp only [addQuadDiff_apply, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul,
        smul_add, smul_sub]
      module
  have hC_bound : ∀ x z : X, ρ ((φ (x, z) : Y) - (C (x, z) : Y)) ≤
      ENNReal.ofReal (fatouPsi α z z * α (x, 0)) := by
    intro x z
    let u : ℕ → Y := fun n ↦ ((1 / 4 : ℝ) ^ n) • (φ (x, ((2 : ℝ) ^ n) • z) : Y) - (φ (x, z) : Y)
    have hlim : ρ.Tendsto u Filter.atTop ((C (x, z) : Y) - (φ (x, z) : Y)) := by
      have h1 :=
        ρ.tendsto_add_const (ρ.tendsto_restrictSpace_iff.1 (hClim (x, z))) (-(φ (x, z) : Y))
      simpa [u, sub_eq_add_neg] using h1
    rw [ρ.map_sub_rev]
    refine hFatou.le_of_eventually_le
      (fun n ↦ ρ.space.sub_mem (ρ.space.smul_mem _ (φ _).2) (φ _).2)
      (ρ.space.sub_mem (C _).2 (φ _).2) hlim (Filter.Eventually.of_forall fun n ↦ ?_)
    refine (right_pow_bound hα_nonneg hφx0 hφ_bound n x z).trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_right ?_ (hα_nonneg _)
    rw [fatouPsi_apply]
    exact (hα_sum z z).sum_le_tsum (Finset.range n) fun j _ ↦
      mul_nonneg (by positivity) (hα_nonneg _)
  refine ⟨C, ⟨hC_eq.isAdditiveQuadratic, hC_bound⟩, fun D ⟨hD_aq, hD_bound⟩ ↦ ?_⟩
  funext ⟨x, z⟩
  refine (eq_of_dyadic_scale_bound ρ (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    (fun k ↦ mul_nonneg (fatouPsi_nonneg hα_nonneg _ _) (hα_nonneg _))
    (fun k ↦ mul_nonneg (fatouPsi_nonneg hα_nonneg _ _) (hα_nonneg _)) ?_ x z
    (fun k ↦ by
      simpa [Submodule.coe_smul] using
        congrArg Subtype.val (hC_eq.isAdditiveQuadratic.map_pow_two_smul_right k x z))
    (fun k ↦ by
      simpa [Submodule.coe_smul] using congrArg Subtype.val (hD_aq.map_pow_two_smul_right k x z))
    (fun k ↦ by rw [ρ.map_sub_rev]; exact hC_bound x (((2 : ℝ) ^ k) • z))
    (fun k ↦ hD_bound x (((2 : ℝ) ^ k) • z))).symm
  have hreal0 := (tendsto_fatouPsi_tail_zero hα_sum z).mul_const (α (x, 0))
  rw [zero_mul] at hreal0; convert hreal0 using 1; ext k; ring

section MainStability

/-- Generalized Hyers–Ulam stability of the additive-quadratic functional equation in a
`ρ`-complete convex modular space satisfying the Fatou property (`Theorem 2.2`,
Equation `(2.4)`). -/
theorem stability_fatou {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex]
    (hComp : ρ.IsCompleteSpace) (hFatou : ρ.HasFatouProperty)
    {α : X × X → ℝ} (hα_nonneg : ∀ p : X × X, 0 ≤ α p)
    (hα_sum1 : ∀ x y : X,
      Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y)))
    (hα_sum2 : ∀ x y : X,
      Summable (fun j : ℕ ↦ (1 / 4 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y)))
    {φ : X × X → ρ.space} (hφ0z : ∀ z : X, φ (0, z) = 0) (hφx0 : ∀ x : X, φ (x, 0) = 0)
    (hφ_bound : ∀ x y z w : X,
      ρ (addQuadDiff φ x y z w : ρ.space) ≤ ENNReal.ofReal (α (x, y) * α (z, w))) :
    ∃! H : X × X → ρ.space, IsAdditiveQuadratic H ∧
      ∀ x z : X, ρ ((φ (x, z) : Y) - (H (x, z) : Y)) ≤
        ENNReal.ofReal (min (fatouPhi α x x * α (z, 0)) (α (x, 0) * fatouPsi α z z)) := by
  rcases stability_fatou_left hComp hFatou hα_nonneg hα_sum1 hφ0z hφx0 hφ_bound with
    ⟨A, ⟨hA_aq, hA_bound⟩, hA_uniq⟩
  rcases stability_fatou_right hComp hFatou hα_nonneg hα_sum2 hφ0z hφx0 hφ_bound with
    ⟨C, ⟨hC_aq, hC_bound⟩, _⟩
  have hCA : C = A := by
    funext ⟨x, z⟩
    refine eq_of_dyadic_scale_bound ρ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (fun n ↦ mul_nonneg (fatouPsi_nonneg hα_nonneg _ _) (hα_nonneg _))
      (fun n ↦ mul_nonneg (fatouPhi_nonneg hα_nonneg _ _) (hα_nonneg _)) ?_ x z
      (fun n ↦ by
        simpa [Submodule.coe_smul] using congrArg Subtype.val (hC_aq.map_pow_two_smul_left n x z))
      (fun n ↦ by
        simpa [Submodule.coe_smul] using congrArg Subtype.val (hA_aq.map_pow_two_smul_left n x z))
      (fun n ↦ by rw [ρ.map_sub_rev]; exact hC_bound (((2 : ℝ) ^ n) • x) z)
      (fun n ↦ hA_bound (((2 : ℝ) ^ n) • x) z)
    have ht1 : Filter.Tendsto
        (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (fatouPsi α z z * α (((2 : ℝ) ^ n) • x, 0)))
        Filter.atTop (nhds 0) := by
      have h1 := (hα_sum1 x 0).tendsto_atTop_zero.mul_const (fatouPsi α z z)
      rw [zero_mul] at h1; convert h1 using 1; ext n; simp [smul_zero]; ring
    have ht2 : Filter.Tendsto
        (fun n : ℕ ↦
          (1 / 2 : ℝ) ^ (n + 1) * (fatouPhi α (((2 : ℝ) ^ n) • x) (((2 : ℝ) ^ n) • x) * α (z, 0)))
        Filter.atTop (nhds 0) := by
      have h2 := ((tendsto_fatouPhi_tail_zero hα_sum1 x).const_mul (1 / 2 : ℝ)).mul_const (α (z, 0))
      rw [mul_zero, zero_mul] at h2; convert h2 using 1; ext n; rw [pow_succ']; ring
    have hsum := ht1.add ht2
    rw [add_zero] at hsum; convert hsum using 1; ext n; ring
  subst hCA
  refine ⟨C, ⟨hC_aq, fun x z ↦ ?_⟩, fun H ⟨hH_aq, hH_bound⟩ ↦ ?_⟩
  · rw [ENNReal.ofReal_min]
    refine le_min (hA_bound x z) ?_
    simpa [mul_comm] using hC_bound x z
  · exact hA_uniq H
      ⟨hH_aq, fun x z ↦ (hH_bound x z).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩

end MainStability

section Corollaries

private lemma rpow_two_pow_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (r : ℝ) (j : ℕ) (x : X) :
    ‖((2 : ℝ) ^ j) • x‖ ^ r = ((2 : ℝ) ^ r) ^ j * ‖x‖ ^ r := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity) (norm_nonneg x),
    ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ) r,
    Real.rpow_mul zero_le_two, Real.rpow_natCast]

/-- Hyers–Ulam–Rassias power-norm stability of the additive-quadratic functional equation in a
`ρ`-complete convex modular space (`Corollary 2.3`, Equation `(2.12)`). -/
theorem stability_fatou_rpow {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex]
    (hComp : ρ.IsCompleteSpace) (hFatou : ρ.HasFatouProperty)
    {r θ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hθ : 0 < θ)
    {φ : X × X → ρ.space} (hφ0z : ∀ z : X, φ (0, z) = 0) (hφx0 : ∀ x : X, φ (x, 0) = 0)
    (hφ_bound : ∀ x y z w : X,
      ρ (addQuadDiff φ x y z w : ρ.space) ≤
        ENNReal.ofReal (θ * (‖x‖ ^ r + ‖y‖ ^ r) * (‖z‖ ^ r + ‖w‖ ^ r))) :
    ∃! H : X × X → ρ.space, IsAdditiveQuadratic H ∧
      ∀ x z : X, ρ ((φ (x, z) : Y) - (H (x, z) : Y)) ≤
        ENNReal.ofReal (2 * θ * ‖z‖ ^ r * ‖x‖ ^ r / (4 - 2 ^ r)) := by
  let α : X × X → ℝ := fun p ↦ Real.sqrt θ * (‖p.1‖ ^ r + ‖p.2‖ ^ r)
  have hα_nonneg : ∀ p : X × X, 0 ≤ α p := fun p ↦
    mul_nonneg (Real.sqrt_nonneg θ)
      (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
  have h2r_lt2 : (2 : ℝ) ^ r < 2 := by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hr1
  have hq1_nonneg : 0 ≤ (2 : ℝ) ^ r / 2 := div_nonneg (Real.rpow_nonneg zero_le_two _) zero_le_two
  have hq1_lt1 : (2 : ℝ) ^ r / 2 < 1 := (div_lt_one two_pos).2 h2r_lt2
  have hq2_nonneg : 0 ≤ (2 : ℝ) ^ r / 4 := div_nonneg (Real.rpow_nonneg zero_le_two _) (by norm_num)
  have hq2_lt1 : (2 : ℝ) ^ r / 4 < 1 := (div_lt_one (by norm_num : (0 : ℝ) < 4)).2 (by linarith)
  have hterm1 : ∀ (x y : X) (j : ℕ),
      (1 / 2 : ℝ) ^ (j + 1) * α (((2 : ℝ) ^ j) • x, ((2 : ℝ) ^ j) • y) =
        ((1 / 2 : ℝ) * Real.sqrt θ * (‖x‖ ^ r + ‖y‖ ^ r)) * ((2 : ℝ) ^ r / 2) ^ j := by
    intro x y j; dsimp only [α]
    simp only [rpow_two_pow_smul, pow_succ', div_pow]; ring
  have hterm2 : ∀ (x y : X) (j : ℕ),
      (1 / 4 : ℝ) ^ (j + 1) * α (((2 : ℝ) ^ j) • x, ((2 : ℝ) ^ j) • y) =
        ((1 / 4 : ℝ) * Real.sqrt θ * (‖x‖ ^ r + ‖y‖ ^ r)) * ((2 : ℝ) ^ r / 4) ^ j := by
    intro x y j; dsimp only [α]
    simp only [rpow_two_pow_smul, pow_succ', div_pow]; ring
  have hα_sum1 : ∀ x y : X,
      Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y)) :=
    fun x y ↦ by
      simp_rw [hterm1]; exact (summable_geometric_of_lt_one hq1_nonneg hq1_lt1).mul_left _
  have hα_sum2 : ∀ x y : X,
      Summable (fun j : ℕ ↦ (1 / 4 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y)) :=
    fun x y ↦ by
      simp_rw [hterm2]; exact (summable_geometric_of_lt_one hq2_nonneg hq2_lt1).mul_left _
  have hbound : ∀ x y z w : X,
      ρ (addQuadDiff φ x y z w : ρ.space) ≤ ENNReal.ofReal (α (x, y) * α (z, w)) := by
    intro x y z w; refine (hφ_bound x y z w).trans_eq ?_; congr 1; dsimp only [α]
    have hsq : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ.le
    linear_combination -(‖x‖ ^ r + ‖y‖ ^ r) * (‖z‖ ^ r + ‖w‖ ^ r) * hsq
  have hmin : ∀ x z : X, min (fatouPhi α x x * α (z, 0)) (α (x, 0) * fatouPsi α z z) =
      2 * θ * ‖z‖ ^ r * ‖x‖ ^ r / (4 - 2 ^ r) := by
    intro x z
    have hsq : Real.sqrt θ * Real.sqrt θ = θ := Real.mul_self_sqrt hθ.le
    have hphi_val : fatouPhi α x x = 2 * Real.sqrt θ * ‖x‖ ^ r / (2 - 2 ^ r) := by
      rw [fatouPhi_apply]; simp_rw [hterm1]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq1_nonneg hq1_lt1]
      have hne : 2 - (2 : ℝ) ^ r ≠ 0 := by linarith
      field_simp; ring
    have hpsi_val : fatouPsi α z z = 2 * Real.sqrt θ * ‖z‖ ^ r / (4 - 2 ^ r) := by
      rw [fatouPsi_apply]; simp_rw [hterm2]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq2_nonneg hq2_lt1]
      have hne : 4 - (2 : ℝ) ^ r ≠ 0 := by linarith
      field_simp; ring
    have hα0 : ∀ u : X, α (u, 0) = Real.sqrt θ * ‖u‖ ^ r := fun u ↦ by
      simp [α, Real.zero_rpow hr0.ne']
    have hleft_prod : fatouPhi α x x * α (z, 0) = 2 * θ * ‖z‖ ^ r * ‖x‖ ^ r / (2 - 2 ^ r) := by
      rw [hphi_val, hα0]
      linear_combination (2 * ‖z‖ ^ r * ‖x‖ ^ r / (2 - 2 ^ r)) * hsq
    have hright_prod : α (x, 0) * fatouPsi α z z = 2 * θ * ‖z‖ ^ r * ‖x‖ ^ r / (4 - 2 ^ r) := by
      rw [hα0, hpsi_val]
      linear_combination (2 * ‖z‖ ^ r * ‖x‖ ^ r / (4 - 2 ^ r)) * hsq
    rw [hleft_prod, hright_prod, min_eq_right]
    refine div_le_div_of_nonneg_left ?_ (by linarith) (by linarith)
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hmain := stability_fatou hComp hFatou hα_nonneg hα_sum1 hα_sum2 hφ0z hφx0 hbound
  simpa only [hmin] using hmain

/-- Classical Hyers–Ulam constant-bound stability of the additive-quadratic functional equation
in a `ρ`-complete convex modular space (`Corollary 2.4`). -/
theorem stability_fatou_const {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {ρ : FunctionModular ℝ Y} [ρ.IsConvex]
    (hComp : ρ.IsCompleteSpace) (hFatou : ρ.HasFatouProperty)
    {ε : ℝ} (hε : 0 < ε)
    {φ : X × X → ρ.space} (hφ0z : ∀ z : X, φ (0, z) = 0) (hφx0 : ∀ x : X, φ (x, 0) = 0)
    (hφ_bound : ∀ x y z w : X,
      ρ (addQuadDiff φ x y z w : ρ.space) ≤ ENNReal.ofReal (ε ^ 2)) :
    ∃! H : X × X → ρ.space, IsAdditiveQuadratic H ∧
      ∀ x z : X, ρ ((φ (x, z) : Y) - (H (x, z) : Y)) ≤
        ENNReal.ofReal (ε ^ 2 / 3) := by
  let α : X × X → ℝ := fun _ ↦ ε
  have hα_nonneg : ∀ p : X × X, 0 ≤ α p := fun _ ↦ hε.le
  have hterm1 : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) * ε = ((1 / 2 : ℝ) * ε) * (1 / 2 : ℝ) ^ j :=
    fun j ↦ by rw [pow_succ']; ring
  have hterm2 : ∀ j : ℕ, (1 / 4 : ℝ) ^ (j + 1) * ε = ((1 / 4 : ℝ) * ε) * (1 / 4 : ℝ) ^ j :=
    fun j ↦ by rw [pow_succ']; ring
  have hα_sum1 : ∀ x y : X,
      Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y)) :=
    fun _ _ ↦ by
      dsimp only [α]; simp_rw [hterm1]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hα_sum2 : ∀ x y : X,
      Summable (fun j : ℕ ↦ (1 / 4 : ℝ) ^ (j + 1) * α ((2 : ℝ) ^ j • x, (2 : ℝ) ^ j • y)) :=
    fun _ _ ↦ by
      dsimp only [α]; simp_rw [hterm2]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hbound : ∀ x y z w : X,
      ρ (addQuadDiff φ x y z w : ρ.space) ≤ ENNReal.ofReal (α (x, y) * α (z, w)) :=
    fun x y z w ↦ by simpa [α, sq] using hφ_bound x y z w
  have hmin :
      ∀ x z : X, min (fatouPhi α x x * α (z, 0)) (α (x, 0) * fatouPsi α z z) = ε ^ 2 / 3 := by
    intro x z
    have hphi_val : fatouPhi α x x = ε := by
      rw [fatouPhi_apply]; dsimp only [α]; simp_rw [hterm1]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hpsi_val : fatouPsi α z z = ε / 3 := by
      rw [fatouPsi_apply]; dsimp only [α]; simp_rw [hterm2]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hleft_prod : fatouPhi α x x * α (z, 0) = ε ^ 2 := by
      rw [hphi_val]; dsimp only [α]; ring
    have hright_prod : α (x, 0) * fatouPsi α z z = ε ^ 2 / 3 := by
      rw [hpsi_val]; dsimp only [α]; ring
    rw [hleft_prod, hright_prod, min_eq_right]; nlinarith
  have hmain := stability_fatou hComp hFatou hα_nonneg hα_sum1 hα_sum2 hφ0z hφx0 hbound
  simpa only [hmin] using hmain

end Corollaries

end Papers.arxiv_2406_15436
