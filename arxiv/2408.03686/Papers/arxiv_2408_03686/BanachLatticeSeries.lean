module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "On collectively
   sigma-Levi sets of operators", arXiv:2408.03686 (v1, 2024-08-07),
   https://arxiv.org/abs/2408.03686v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03686.BanachLattices
public import Papers.arxiv_2408_03686.OrderConvergence

/-!
# Infinite $\ell^1$-Weighted Series of Collectively Order-Null Families in Banach Lattices

This module formalizes Section 2, Theorem 1 (`\label{elem BL prop}`, lines 335–381) of Emelyanov's
paper *On collectively $\sigma$-Levi sets of operators* (`arXiv:2408.03686`), extending
Proposition 1 `ii)` and `iv)` to infinite $\ell^1$-weighted series in a Banach lattice $E$:

1. **Norm-convergent $\ell^1$-series helpers in Banach lattices**:
   - Absolute summability of `i ↦ α i • p i` when `Summable (fun i ↦ |α i|)` and `‖p i‖ ≤ C`.
   - Lattice modulus bound `|∑' i, x i| ≤ ∑' i, |x i|` in any normed lattice (via closedness of the
     order cone and continuity of `|·|`).
   - Regulator decrease `p_n := ∑' i, |α i| • p_{i, n} ↓ 0` when each `p_{i, n} ↓ 0` in `B_E` and
     `Summable (fun i ↦ |α i|)` (lines 366–377).
2. **Theorem 1, Part 1 — sharp repaired formulations (`\label{elem BL prop}`, lines 335–346)**:
   - **Fixed-weight $\ell^1$-series (`collOrderNull_tsum_fixed_weights`)**: for ANY fixed
     summable scalar sequence `α : ℕ → ℝ` (`Summable (fun i ↦ |α i|)`), if `p_i ↓ 0` in `B_E`
     regulates `A_i` (`|a_{i, n}| ≤ p_{i, n}`), then `{(∑' i, α_i • a_{i, n})_n : a_i ∈ A_i}` is
     collectively order-null (the exact statement proved on lines 357–377).
   - **Varying-weight $\ell^1$-series under a common regulator (`collOrderNull_tsum_of_uniform`)**:
     if a single `p ↓ 0` in `E` regulates every `A_i` simultaneously (`|a_{i, n}| ≤ p_n` for all
     `i, n` and `a ∈ A_i`), then for any `M ≥ 0` the varying-weight set
     `{(∑' i, α_i • a_{i, n})_n : a_i ∈ A_i, Summable |α|, ∑' i, |α_i| ≤ M}` is collectively
     order-null (assuming `E` is a Banach lattice). Allowing both `(p_{i, n})` to depend on `i`
     and `(α_i)` to vary over `∑ |α_i| ≤ 1` is refuted even on `E = ℝ` in `Errata.lean`.
3. **Theorem 1, Part 2 — unconditional single-set statement (`\label{elem BL prop}`,
   lines 346–353)**:
   - `collOrderNull_tsum_of_collOrderNull`: in any Banach lattice `E`, for every `M > 0` (and
     more generally every `M : ℝ`) and every collectively order-null family `A ⊆ E^ℕ`, the set
     `{(∑' i, α_i • a_{i, n})_n : a_i ∈ A, Summable |α|, ∑' i, |α_i| ≤ M}` is collectively
     order-null (used in Section 3, Theorem 2 `\label{prop2iii-CLS}`, lines 557–574).

## Main declarations

- `Papers.arxiv_2408_03686.summable_smul_of_summable_abs_of_norm_le`,
  `Papers.arxiv_2408_03686.abs_tsum_le_of_summable`,
  `Papers.arxiv_2408_03686.abs_tsum_le_tsum_abs`,
  `Papers.arxiv_2408_03686.tsum_nonneg_of_nonneg`,
  `Papers.arxiv_2408_03686.tsum_le_tsum_of_le`,
  `Papers.arxiv_2408_03686.tendstoDown_tsum_abs_smul`
- `Papers.arxiv_2408_03686.collOrderNull_tsum_fixed_weights`,
  `Papers.arxiv_2408_03686.collOrderNull_tsum_of_uniform`,
  `Papers.arxiv_2408_03686.collOrderNull_tsum_of_collOrderNull`

## Source correspondence

- `main.tex`:
  - Section 2, Theorem `\label{elem BL prop}` (`lines 335--381`):
    `Papers.arxiv_2408_03686.tendstoDown_tsum_abs_smul`,
    `Papers.arxiv_2408_03686.collOrderNull_tsum_fixed_weights`,
    `Papers.arxiv_2408_03686.collOrderNull_tsum_of_uniform`,
    `Papers.arxiv_2408_03686.collOrderNull_tsum_of_collOrderNull`.

## Formalization Notes

- **Section 2, Theorem 1, Part 1 (`\label{elem BL prop}`, lines 335–345)**:
  Lines 342–345 write $\sum_{i=1}^\infty \alpha_i \mathcal{A}_i$ with $(\alpha_i)$ varying over
  $\sum_{i=1}^\infty |\alpha_i| \le 1$ inside the set comprehension while allowing the regulators
  $p_{i, n} \in B_E$ to depend on $i$, whereas the proof on lines 357–377 fixes $(\alpha_i)$ and
  constructs $p_n := \sum_{i=1}^\infty |\alpha_i| p_{i, n}$ depending on $(\alpha_i)$. Varying
  $(\alpha_i)$ with $i$-dependent $(p_{i, n})$ fails on $E = \mathbb{R}$ (proved in `Errata.lean`
  and documented in `README.md#formalization-notes`). Both sharp repaired forms
  (`collOrderNull_tsum_fixed_weights`
  and `collOrderNull_tsum_of_uniform`) and Part 2 (`collOrderNull_tsum_of_collOrderNull`) are
  proved here.
-/

@[expose] public section

namespace Papers.arxiv_2408_03686

open Filter Topology VectorLattice
open scoped Papers.arxiv_2408_03686

section SeriesHelpers

/-- Absolute summability of `i ↦ α i • v i` in a Banach space when `Summable (fun i ↦ |α i|)` and
`‖v i‖ ≤ C`. -/
theorem summable_smul_of_summable_abs_of_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α : ℕ → ℝ} (hα : Summable fun i ↦ |α i|) {v : ℕ → E} {C : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ C) :
    Summable fun i ↦ α i • v i := by
  refine (hα.mul_right (max C 0)).of_norm_bounded fun i ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hv i).trans (le_max_left C 0)) (abs_nonneg (α i))

/-- In a normed lattice, `x ≤ y` passes to norm limits of sequences. -/
private lemma le_of_tendsto_of_tendsto_norm {E : Type*}
    [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
    {u v : ℕ → E} {a b : E}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b)) (hle : ∀ n, u n ≤ v n) :
    a ≤ b := by
  have hclosed : IsClosed {p : E × E | p.1 ≤ p.2} := by
    have hset : {p : E × E | p.1 ≤ p.2} = (fun p : E × E ↦ (p.1 - p.2)⁺) ⁻¹' {0} := by
      ext p
      simp [posPart_eq_zero]
    rw [hset]
    exact isClosed_singleton.preimage
      ((continuous_fst.sub continuous_snd).sup continuous_const)
  exact hclosed.mem_of_tendsto (hu.prodMk_nhds hv) (Eventually.of_forall hle)

private lemma tendstoDown_finset_sum {E : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {m : ℕ} {q : ℕ → ℕ → E} (hq : ∀ i, TendstoDown (q i) 0) :
    TendstoDown (fun n ↦ ∑ i ∈ Finset.range m, q i n) 0 := by
  induction m with
  | zero =>
    refine ⟨fun _ _ _ ↦ le_rfl, ?_, fun w hw ↦ hw ⟨0, rfl⟩⟩
    rintro _ ⟨_, rfl⟩
    exact le_rfl
  | succ m ih =>
    simpa only [Finset.sum_range_succ] using tendstoDown_add_zero_nat ih (hq m)

section NormedLatticeSums

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]

/-- In a normed lattice, if `x : ℕ → E` and `y : ℕ → E` are summable with `|x i| ≤ y i` for all `i`,
then `|∑' i, x i| ≤ ∑' i, y i`. -/
theorem abs_tsum_le_of_summable {x y : ℕ → E} (hx : Summable x) (hy : Summable y)
    (hxy : ∀ i, |x i| ≤ y i) :
    |∑' i, x i| ≤ ∑' i, y i := by
  have hcont_abs : Continuous (fun z : E ↦ |z|) := continuous_id.sup continuous_neg
  have hu : Tendsto (fun m ↦ |∑ i ∈ Finset.range m, x i|) atTop (𝓝 |∑' i, x i|) :=
    (hcont_abs.tendsto _).comp hx.hasSum.tendsto_sum_nat
  have hv : Tendsto (fun m ↦ ∑ i ∈ Finset.range m, y i) atTop (𝓝 (∑' i, y i)) :=
    hy.hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto_norm hu hv fun m ↦ ?_
  have habs_sum : ∀ s : Finset ℕ, |∑ i ∈ s, x i| ≤ ∑ i ∈ s, |x i| := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih =>
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
      exact (abs_add_le _ _).trans (add_le_add le_rfl ih)
  exact (habs_sum (Finset.range m)).trans (Finset.sum_le_sum fun i _ ↦ hxy i)

/-- Triangle inequality `|∑' i, x i| ≤ ∑' i, |x i|` in a normed lattice. -/
theorem abs_tsum_le_tsum_abs {x : ℕ → E} (hx : Summable x) (hx_abs : Summable fun i ↦ |x i|) :
    |∑' i, x i| ≤ ∑' i, |x i| :=
  abs_tsum_le_of_summable hx hx_abs fun _ ↦ le_rfl

/-- Nonnegativity of `∑' i, y i` for a summable sequence of nonnegative elements in a normed
lattice. -/
theorem tsum_nonneg_of_nonneg {y : ℕ → E} (hy : Summable y) (hy0 : ∀ i, 0 ≤ y i) :
    0 ≤ ∑' i, y i :=
  le_of_tendsto_of_tendsto_norm tendsto_const_nhds hy.hasSum.tendsto_sum_nat
    fun _ ↦ Finset.sum_nonneg fun i _ ↦ hy0 i

/-- Monotonicity of `∑' i, y i ≤ ∑' i, z i` in a normed lattice. -/
theorem tsum_le_tsum_of_le {y z : ℕ → E} (hy : Summable y) (hz : Summable z)
    (hle : ∀ i, y i ≤ z i) :
    (∑' i, y i) ≤ ∑' i, z i :=
  le_of_tendsto_of_tendsto_norm hy.hasSum.tendsto_sum_nat hz.hasSum.tendsto_sum_nat
    fun _ ↦ Finset.sum_le_sum fun i _ ↦ hle i

end NormedLatticeSums

/-- In a Banach lattice `E`, if `(p i)` is a family of sequences in `B_E` with `p i ↓ 0` for each
`i ∈ ℕ` and `α : ℕ → ℝ` satisfies `Summable (fun i ↦ |α i|)`, then `n ↦ ∑' i, |α i| • p i n`
decreases to `0` in order (`TendstoDown (fun n ↦ ∑' i, |α i| • p i n) 0`). -/
theorem tendstoDown_tsum_abs_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    {p : ℕ → ℕ → E} (hp_ball : ∀ i n, ‖p i n‖ ≤ 1) (hp_down : ∀ i, TendstoDown (p i) 0)
    {α : ℕ → ℝ} (hα : Summable fun i ↦ |α i|) :
    TendstoDown (fun n ↦ ∑' i, |α i| • p i n) 0 := by
  have hsum : ∀ n : ℕ, Summable fun i ↦ |α i| • p i n := fun n ↦
    summable_smul_of_summable_abs_of_norm_le (E := E)
      (α := fun i ↦ |α i|) (by simpa only [abs_abs] using hα) (hp_ball · n)
  refine ⟨fun n₁ n₂ hn ↦ ?_, ?_, ?_⟩
  · exact tsum_le_tsum_of_le (hsum n₂) (hsum n₁) fun i ↦
      smul_le_smul_of_nonneg_left ((hp_down i).antitone hn) (abs_nonneg (α i))
  · rintro _ ⟨n, rfl⟩
    exact tsum_nonneg_of_nonneg (hsum n) fun i ↦
      smul_nonneg (abs_nonneg (α i)) ((hp_down i).nonneg n)
  · intro w hw
    set a : E := w⁺
    have ha_le : ∀ n : ℕ, a ≤ ∑' i, |α i| • p i n := fun n ↦
      sup_le (hw ⟨n, rfl⟩) (tsum_nonneg_of_nonneg (hsum n) fun i ↦
        smul_nonneg (abs_nonneg (α i)) ((hp_down i).nonneg n))
    have ha_tail : ∀ m : ℕ, a ≤ ∑' k, |α (k + m)| • p (k + m) 0 := fun m ↦ by
      have hfin_down : TendstoDown (fun n ↦ ∑ i ∈ Finset.range m, |α i| • p i n) 0 :=
        tendstoDown_finset_sum fun i ↦ (hp_down i).smul_zero_of_nonneg (abs_nonneg (α i))
      have hle_fin : ∀ n : ℕ,
          a - ∑' k, |α (k + m)| • p (k + m) 0 ≤ ∑ i ∈ Finset.range m, |α i| • p i n := fun n ↦ by
        have hsplit := (hsum n).sum_add_tsum_nat_add m
        have htail_le : (∑' k, |α (k + m)| • p (k + m) n) ≤
            ∑' k, |α (k + m)| • p (k + m) 0 :=
          tsum_le_tsum_of_le ((hsum n).comp_injective (add_left_injective m))
            ((hsum 0).comp_injective (add_left_injective m)) fun k ↦
              smul_le_smul_of_nonneg_left ((hp_down (k + m)).antitone (Nat.zero_le n))
                (abs_nonneg _)
        have han : a ≤ (∑ i ∈ Finset.range m, |α i| • p i n) +
            ∑' k, |α (k + m)| • p (k + m) 0 := by
          calc a ≤ ∑' i, |α i| • p i n := ha_le n
            _ = (∑ i ∈ Finset.range m, |α i| • p i n) +
                  ∑' k, |α (k + m)| • p (k + m) n := hsplit.symm
            _ ≤ (∑ i ∈ Finset.range m, |α i| • p i n) +
                  ∑' k, |α (k + m)| • p (k + m) 0 := add_le_add_right htail_le _
        exact sub_le_iff_le_add.mpr han
      exact sub_nonpos.mp (hfin_down.isGLB.2 (by rintro _ ⟨n, rfl⟩; exact hle_fin n))
    have ha_norm_bound : ∀ m : ℕ, ‖a‖ ≤ ∑' k, |α (k + m)| := fun m ↦ by
      have hnorm_sum : Summable fun k ↦ ‖|α (k + m)| • p (k + m) 0‖ := by
        refine (hα.comp_injective (add_left_injective m)).of_nonneg_of_le
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (abs_nonneg _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hp_ball (k + m) 0)
      calc ‖a‖ ≤ ‖∑' k, |α (k + m)| • p (k + m) 0‖ :=
            norm_le_norm_of_nonneg_of_le (posPart_nonneg w) (ha_tail m)
        _ ≤ ∑' k, ‖|α (k + m)| • p (k + m) 0‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' k, |α (k + m)| :=
            hnorm_sum.tsum_le_tsum
              (fun k ↦ by
                rw [norm_smul, Real.norm_of_nonneg (abs_nonneg _)]
                exact mul_le_of_le_one_right (abs_nonneg _) (hp_ball (k + m) 0))
              (hα.comp_injective (add_left_injective m))
    have htail_zero : Tendsto (fun m ↦ ∑' k, |α (k + m)|) atTop (𝓝 0) :=
      tendsto_sum_nat_add fun i ↦ |α i|
    have ha_norm_zero : ‖a‖ ≤ 0 := ge_of_tendsto' htail_zero ha_norm_bound
    exact posPart_eq_zero.mp (norm_le_zero_iff.mp ha_norm_zero)

end SeriesHelpers

/-! ### $\ell^1$-Series of Collectively Order-Null Sets -/

section SeriesNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]

/-- Let `E` be a Banach lattice, `(p i)` be sequences in `B_E` with `p i ↓ 0` for each `i ∈ ℕ`, and
`A i ⊆ E^ℕ` satisfy `|a n| ≤ p i n` for all `i, n ∈ ℕ` and `a ∈ A i`. Then for every fixed summable
weight sequence `α : ℕ → ℝ` (`Summable (fun i ↦ |α i|)`), the family
`{(∑' i, α i • a i n)_n : ∀ i, a i ∈ A i}` is collectively order-null. -/
theorem collOrderNull_tsum_fixed_weights
    {p : ℕ → ℕ → E} (hp_ball : ∀ i n, ‖p i n‖ ≤ 1) (hp_down : ∀ i, TendstoDown (p i) 0)
    {A : ℕ → Set (ℕ → E)} (hA : ∀ i, ∀ a ∈ A i, ∀ n, |a n| ≤ p i n)
    {α : ℕ → ℝ} (hα : Summable fun i ↦ |α i|) :
    CollOrderNull
      {x : ℕ → E | ∃ a : ℕ → ℕ → E, (∀ i, a i ∈ A i) ∧ x = fun n ↦ ∑' i, α i • a i n} := by
  rw [collOrderNull_iff]
  refine ⟨fun n ↦ ∑' i, |α i| • p i n, tendstoDown_tsum_abs_smul hp_ball hp_down hα,
    fun x hx n ↦ ?_⟩
  rcases hx with ⟨a, haA, rfl⟩
  dsimp only
  have han_norm : ∀ i, ‖a i n‖ ≤ 1 := fun i ↦
    (HasSolidNorm.solid ((hA i (a i) (haA i) n).trans_eq
      (abs_of_nonneg ((hp_down i).nonneg n)).symm)).trans (hp_ball i n)
  have hsum_a : Summable fun i ↦ α i • a i n :=
    summable_smul_of_summable_abs_of_norm_le hα han_norm
  have hsum_p : Summable fun i ↦ |α i| • p i n :=
    summable_smul_of_summable_abs_of_norm_le
      (by simpa only [abs_abs] using hα) (hp_ball · n)
  exact abs_tsum_le_of_summable hsum_a hsum_p fun i ↦ by
    rw [VectorLattice.abs_smul]
    exact smul_le_smul_of_nonneg_left (hA i (a i) (haA i) n) (abs_nonneg (α i))

/-- In a Banach lattice `E`, if `p : ℕ → E` satisfies `p ↓ 0` and uniformly bounds `|a n| ≤ p n`
for all `i ∈ ℕ`, `a ∈ A i`, and `n ∈ ℕ`, then for any `M : ℝ`, the varying-weight set
`{(∑' i, α i • a i n)_n : (∀ i, a i ∈ A i) ∧ Summable |α| ∧ ∑' i, |α i| ≤ M}` is collectively
order-null. -/
theorem collOrderNull_tsum_of_uniform
    {p : ℕ → E} (hp_down : TendstoDown p 0)
    {A : ℕ → Set (ℕ → E)} (hA : ∀ i, ∀ a ∈ A i, ∀ n, |a n| ≤ p n) (M : ℝ) :
    CollOrderNull
      {x : ℕ → E | ∃ (a : ℕ → ℕ → E) (α : ℕ → ℝ),
        (∀ i, a i ∈ A i) ∧ Summable (fun i ↦ |α i|) ∧ (∑' i, |α i|) ≤ M ∧
          x = fun n ↦ ∑' i, α i • a i n} := by
  rw [collOrderNull_iff]
  let R : ℝ := max M 0
  have hR0 : 0 ≤ R := le_max_right M 0
  refine ⟨fun n ↦ R • p n, hp_down.smul_zero_of_nonneg hR0, fun x hx n ↦ ?_⟩
  rcases hx with ⟨a, α, haA, hα_sum, hα_le, rfl⟩
  dsimp only
  have han_norm : ∀ i, ‖a i n‖ ≤ ‖p n‖ := fun i ↦
    HasSolidNorm.solid ((hA i (a i) (haA i) n).trans_eq
      (abs_of_nonneg (hp_down.nonneg n)).symm)
  have hsum_a : Summable fun i ↦ α i • a i n :=
    summable_smul_of_summable_abs_of_norm_le hα_sum han_norm
  have hsum_p : Summable fun i ↦ |α i| • p n :=
    summable_smul_of_summable_abs_of_norm_le
      (by simpa only [abs_abs] using hα_sum) (fun _ ↦ le_refl ‖p n‖)
  have htsum_smul : (∑' i, |α i| • p n) = (∑' i, |α i|) • p n := by
    let φ : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (p n)
    have hhas : HasSum (fun i ↦ |α i| • p n) ((∑' i, |α i|) • p n) := by
      simpa [φ] using hα_sum.hasSum.mapL φ
    exact hhas.tsum_eq
  calc |∑' i, α i • a i n|
      ≤ ∑' i, |α i| • p n := abs_tsum_le_of_summable hsum_a hsum_p fun i ↦ by
          rw [VectorLattice.abs_smul]
          exact smul_le_smul_of_nonneg_left (hA i (a i) (haA i) n) (abs_nonneg (α i))
    _ = (∑' i, |α i|) • p n := htsum_smul
    _ ≤ R • p n :=
        smul_le_smul_of_nonneg_right (hα_le.trans (le_max_left M 0)) (hp_down.nonneg n)

/-- In a Banach lattice `E`, for any `M : ℝ` and any collectively order-null subset `A ⊆ E^ℕ`, the
set `{(∑' i, α i • a i n)_n : (∀ i, a i ∈ A) ∧ Summable |α| ∧ ∑' i, |α i| ≤ M}` is collectively
order-null. -/
theorem collOrderNull_tsum_of_collOrderNull
    {A : Set (ℕ → E)} (hA : CollOrderNull A) (M : ℝ) :
    CollOrderNull
      {x : ℕ → E | ∃ (a : ℕ → ℕ → E) (α : ℕ → ℝ),
        (∀ i, a i ∈ A) ∧ Summable (fun i ↦ |α i|) ∧ (∑' i, |α i|) ≤ M ∧
          x = fun n ↦ ∑' i, α i • a i n} := by
  obtain ⟨p, hp, hAp⟩ := collOrderNull_iff.mp hA
  exact collOrderNull_tsum_of_uniform hp (fun _ ↦ hAp) M

end SeriesNull

end Papers.arxiv_2408_03686
