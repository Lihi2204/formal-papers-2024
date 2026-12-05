module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.MinimalCode
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.RealGaussianBinomial
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Algebra.BigOperators.Weierstrass
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Cutting Blocking Sets, Rank-Metric Enumeration, and $q$-Binomial Product Bounds

This module develops three foundational components used in the theory of $r$-minimal rank-metric
codes:

1. **Cutting $r$-blocking sets (`IsCuttingBlockingSet`)**: over a finite-dimensional left
   vector space $L$ over a division ring $R$, a subset $S \subseteq L$ is a cutting $r$-blocking
   set if every $(\dim_R L - r)$-dimensional subspace $V \le_R L$ is spanned by $S \cap V$. Over
   a field $F$ with $r \le \dim_F L$, this coincides with `Submodule.IsStrongBlockingSet`
   (`isCuttingBlockingSet_iff_isStrongBlockingSet`); for $0 \in S$ and $r < \dim_R L$,
   Proposition 2.1 characterizes cutting $r$-blocking sets by $(S + W) \cap I \neq \{0\}$ for all
   $(\dim_R L - r - 1)$-dimensional $W$ and $1$-dimensional $I$
   (`isCuttingBlockingSet_iff_add_inter_ne_singleton_zero`).
2. **Real $q$-binomial coefficients and matrix rank factors (`Real.realQBinom`, `qDelta`)**:
   explicit real-valued formulas $\mathrm{bin}_q(n, r)$ (reusing `Real.realQBinom` and
   `Matrix.natCard_fin_rank_eq`) and $\delta_q(n, r)$, finite-field enumeration of
   $r$-dimensional subspaces of $\mathbb{F}_q^n$ (`natCard_finrank_eq_realQBinom`), and
   finite-field enumeration of rank-$r$ matrices in $M_{m \times n}(\mathbb{F}_q)$
   (`card_matrix_rank_eq`, `natCard_matrix_rank_eq`).
3. **Analytic product and sum bounds (Proposition 2.2)**: the Weierstrass-type lower bound
   $\prod_{i=1}^n (1 - a^{-i}) > 1 - a^{-1} - a^{-2} + a^{-5} > 1 - a^{-1} - a^{-2}$ for $a > 1$
   (`one_sub_inv_sub_lt_prod_one_sub_zpow`) and the partial rank-weight sum upper bound for
   $a > (1 + \sqrt{5})/2$ and $1 \le h \le \min(m, n)$
   (`zpow_mul_sum_qDelta_mul_realQBinom_lt`).

## Main declarations

* `IsCuttingBlockingSet`, `isCuttingBlockingSet_def`,
  `isCuttingBlockingSet_iff`, `IsCuttingBlockingSet.mono`,
  `isCuttingBlockingSet_iff_isStrongBlockingSet`,
  `isCuttingBlockingSet_iff_add_inter_ne_singleton_zero`: cutting $r$-blocking sets,
  strong blocking equivalence, and sum-intersection characterization.
* `qDelta`, `qDelta_def`, `qDelta_zero_right`, `qDelta_succ`, `qDelta_eq_zero_of_lt`,
  `qDelta_nonneg`, `qDelta_pos`, `qDelta_le_pow`: matrix full-rank factor $\delta_q(n, r)$.
* `natCard_finrank_eq_realQBinom`, `card_matrix_rank_eq`,
  `natCard_matrix_rank_eq`: subspace and rank-$r$ matrix enumeration over finite fields.
* `one_sub_inv_sub_lt_prod_one_sub_zpow`, `zpow_mul_sum_qDelta_mul_realQBinom_lt`:
  Weierstrass-type lower bound and rank-sum upper bound.
* `isCuttingBlockingSet_zmod_two_fin_two_witness`,
  `not_isCuttingBlockingSet_zmod_two_fin_two_witness`,
  `card_matrix_fin_two_zmod_two_rank_one_witness`,
  `zpow_mul_sum_qDelta_mul_realQBinom_two_witness`: concrete non-vacuity and sharpness witnesses.

## Source correspondence

* `main.tex`:
  * Section 2.2 (lines 268–285):
    * Definition 2.4 (`IsCuttingBlockingSet`, `IsCuttingBlockingSet.mono`,
      `isCuttingBlockingSet_iff_isStrongBlockingSet`).
    * Proposition 2.1 (`isCuttingBlockingSet_iff_add_inter_ne_singleton_zero`).
  * Section 2.3 (lines 288–330):
    * Equations (2.4)–(2.5) (`Real.realQBinom`, `qDelta`, `Real.realQBinom_natCast`).
    * Line 298 counting identities (`natCard_finrank_eq_realQBinom`, `card_matrix_rank_eq`).
    * Proposition 2.2(1) (`one_sub_inv_sub_lt_prod_one_sub_zpow`).
    * Proposition 2.2(2) (`zpow_mul_sum_qDelta_mul_realQBinom_lt`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15592

/-! ### Cutting $r$-blocking sets -/


section CuttingBlockingSet

open scoped Pointwise

section DivisionRing

/-- A subset `S : Set L` of a left `R`-vector space `L` is a *cutting $r$-blocking set* if every
subspace `V : Submodule R L` of dimension `Module.finrank R L - r` is spanned over `R` by
`S ∩ (V : Set L)`. -/
def IsCuttingBlockingSet (R : Type*) {L : Type*} [DivisionRing R] [AddCommGroup L] [Module R L]
    (S : Set L) (r : ℕ) : Prop :=
  ∀ V : Submodule R L, Module.finrank R V = Module.finrank R L - r →
    Submodule.span R (S ∩ (V : Set L)) = V

/-- Definitional expansion of `IsCuttingBlockingSet`. -/
theorem isCuttingBlockingSet_def (R : Type*) {L : Type*} [DivisionRing R] [AddCommGroup L]
    [Module R L] (S : Set L) (r : ℕ) :
    IsCuttingBlockingSet R S r =
      ∀ V : Submodule R L, Module.finrank R V = Module.finrank R L - r →
        Submodule.span R (S ∩ (V : Set L)) = V :=
  rfl

variable {R L : Type*} [DivisionRing R] [AddCommGroup L] [Module R L]

/-- Unfolding characterization of `IsCuttingBlockingSet`. -/
@[simp, grind =]
theorem isCuttingBlockingSet_iff {S : Set L} {r : ℕ} :
    IsCuttingBlockingSet R S r ↔
      ∀ V : Submodule R L, Module.finrank R V = Module.finrank R L - r →
        Submodule.span R (S ∩ (V : Set L)) = V :=
  Iff.rfl

/-- Enlarging a cutting $r$-blocking set preserves the cutting $r$-blocking property. -/
theorem IsCuttingBlockingSet.mono {S S' : Set L} {r : ℕ}
    (hS : IsCuttingBlockingSet R S r) (hSS' : S ⊆ S') :
    IsCuttingBlockingSet R S' r := by
  intro V hV
  refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_right) ?_
  calc
    V = Submodule.span R (S ∩ (V : Set L)) := (hS V hV).symm
    _ ≤ Submodule.span R (S' ∩ (V : Set L)) :=
      Submodule.span_mono (Set.inter_subset_inter_left _ hSS')

variable [FiniteDimensional R L]

private lemma exists_hyperplane_and_line_between {T V : Submodule R L} (hTV : T < V) :
    ∃ W I : Submodule R L,
      T ≤ W ∧ W ≤ V ∧ I ≤ V ∧ W ⊔ I = V ∧ W ⊓ I = ⊥ ∧
        Module.finrank R W + 1 = Module.finrank R V ∧ Module.finrank R I = 1 := by
  obtain ⟨u, huV, huT⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hTV)
  let T' : Submodule R V := T.comap V.subtype
  let u' : V := ⟨u, huV⟩
  have hu'T' : u' ∉ T' := huT
  have hu'ne : u' ≠ 0 := fun h0 ↦ hu'T' (h0 ▸ T'.zero_mem)
  have hu0 : u ≠ 0 := fun h0 ↦ hu'ne (Subtype.ext h0)
  obtain ⟨W₀, hW₀⟩ := Submodule.exists_isCompl (T' ⊔ Submodule.span R {u'})
  let W' : Submodule R V := T' ⊔ W₀
  have hW'inf : W' ⊓ Submodule.span R {u'} = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxW', hxu'⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxu'
    obtain ⟨a, rfl⟩ := hxu'
    rw [SetLike.mem_coe, Submodule.mem_sup] at hxW'
    obtain ⟨t, ht, w, hw, htw⟩ := hxW'
    have hwU : w ∈ T' ⊔ Submodule.span R {u'} := by
      have h1 : w = a • u' - t := eq_sub_of_add_eq' htw
      rw [h1]
      exact sub_mem (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.subset_span rfl)))
        (Submodule.mem_sup_left ht)
    have hw0 : w = 0 := by
      have hmem : w ∈ (T' ⊔ Submodule.span R {u'}) ⊓ W₀ := ⟨hwU, hw⟩
      rwa [hW₀.inf_eq_bot, Submodule.mem_bot] at hmem
    rw [hw0, add_zero] at htw
    have ha0 : a = 0 := by
      by_contra ha
      apply hu'T'
      have hmem : a⁻¹ • (a • u') ∈ T' := T'.smul_mem a⁻¹ (htw ▸ ht)
      rwa [inv_smul_smul₀ ha] at hmem
    simp [ha0]
  have hW'sup : W' ⊔ Submodule.span R {u'} = ⊤ := by
    change (T' ⊔ W₀) ⊔ Submodule.span R {u'} = ⊤
    rw [sup_right_comm, hW₀.sup_eq_top]
  have hdimW' : Module.finrank R W' + 1 = Module.finrank R V := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W' (Submodule.span R {u'})
    rw [hW'sup, hW'inf, finrank_top, finrank_bot, add_zero, finrank_span_singleton hu'ne] at h
    exact h.symm
  let W : Submodule R L := W'.map V.subtype
  let I : Submodule R L := Submodule.span R {u}
  have hTW : T ≤ W := fun x hx ↦ ⟨⟨x, hTV.le hx⟩, Submodule.mem_sup_left hx, rfl⟩
  have hWV : W ≤ V := Submodule.map_subtype_le V W'
  have hIV : I ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huV)
  have hWI_inf : W ⊓ I = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨x', hx'W', rfl⟩, hxI⟩
    have hx'I' : x' ∈ Submodule.span R {u'} := by
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hxI
      rw [Submodule.mem_span_singleton]
      obtain ⟨a, ha⟩ := hxI
      exact ⟨a, Subtype.ext ha⟩
    have hx'bot : x' ∈ W' ⊓ Submodule.span R {u'} := ⟨hx'W', hx'I'⟩
    rw [hW'inf, Submodule.mem_bot] at hx'bot
    simp [hx'bot]
  have hWI_sup : W ⊔ I = V := by
    refine le_antisymm (sup_le hWV hIV) fun x hxV ↦ ?_
    have hx' : (⟨x, hxV⟩ : V) ∈ W' ⊔ Submodule.span R {u'} := hW'sup.symm ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hx'
    obtain ⟨w', hw', z', hz', hwz⟩ := hx'
    rw [Submodule.mem_span_singleton] at hz'
    obtain ⟨a, rfl⟩ := hz'
    have hxeq : (w' : L) + a • u = x := congrArg Subtype.val hwz
    rw [← hxeq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨w', hw', rfl⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem _ a (Submodule.subset_span rfl)))
  refine ⟨W, I, hTW, hWV, hIV, hWI_sup, hWI_inf, ?_, finrank_span_singleton hu0⟩
  rw [Submodule.finrank_map_subtype_eq]
  exact hdimW'

/-- For `S : Set L` containing `0` and `r < Module.finrank R L`, `S` is a cutting $r$-blocking
set of `L` if and only if `(S + (W : Set L)) ∩ (I : Set L) ≠ {0}` for all subspaces
`W, I : Submodule R L` with `Module.finrank R W = Module.finrank R L - r - 1` and
`Module.finrank R I = 1`. -/
theorem isCuttingBlockingSet_iff_add_inter_ne_singleton_zero {S : Set L} (h0 : (0 : L) ∈ S)
    {r : ℕ} (hr : r < Module.finrank R L) :
    IsCuttingBlockingSet R S r ↔
      ∀ W I : Submodule R L,
        Module.finrank R W = Module.finrank R L - r - 1 →
        Module.finrank R I = 1 →
        ((S + (W : Set L)) ∩ (I : Set L)) ≠ {0} := by
  rw [isCuttingBlockingSet_iff]
  constructor
  · intro hS W I hW hI heq
    have h0mem : (0 : L) ∈ (S + (W : Set L)) ∩ (I : Set L) :=
      ⟨⟨0, h0, 0, W.zero_mem, add_zero 0⟩, I.zero_mem⟩
    have hsub : (S + (W : Set L)) ∩ (I : Set L) ⊆ (W : Set L) := by
      rw [heq]
      exact Set.singleton_subset_iff.mpr W.zero_mem
    by_cases hWI : W ⊓ I = ⊥
    · have hdim_sup : Module.finrank R ↥(W ⊔ I) = Module.finrank R L - r := by
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W I
        rw [hWI, finrank_bot, add_zero, hW, hI] at hgrass
        omega
      have hspan : Submodule.span R (S ∩ ((W ⊔ I : Submodule R L) : Set L)) = W ⊔ I :=
        hS (W ⊔ I) hdim_sup
      have hnot_le : ¬ S ∩ ((W ⊔ I : Submodule R L) : Set L) ⊆ (W : Set L) := by
        intro hSW
        have hle : W ⊔ I ≤ W := hspan ▸ Submodule.span_le.mpr hSW
        have hIW : I ≤ W := le_sup_right.trans hle
        have hinf : W ⊓ I = I := inf_eq_right.mpr hIW
        rw [hinf] at hWI
        rw [hWI, finrank_bot] at hI
        omega
      rw [Set.not_subset] at hnot_le
      obtain ⟨s, ⟨hsS, hsWI⟩, hsW⟩ := hnot_le
      rw [SetLike.mem_coe, Submodule.mem_sup] at hsWI
      obtain ⟨w, hwW, i, hiI, rfl⟩ := hsWI
      have hiS : i ∈ S + (W : Set L) :=
        ⟨w + i, hsS, -w, W.neg_mem hwW, show (w + i) + (-w) = i by abel_nf⟩
      have hiW : i ∈ W := hsub ⟨hiS, hiI⟩
      exact hsW (W.add_mem hwW hiW)
    · rw [eq_bot_iff] at hWI
      obtain ⟨x, ⟨hxW, hxI⟩, hx0⟩ := IsConcreteLE.not_le_iff_exists.mp hWI
      have hx_mem : x ∈ (S + (W : Set L)) ∩ (I : Set L) :=
        ⟨⟨0, h0, x, hxW, zero_add x⟩, hxI⟩
      rw [heq, Set.mem_singleton_iff] at hx_mem
      exact hx0 hx_mem
  · intro h V hV
    set T : Submodule R L := Submodule.span R (S ∩ (V : Set L))
    have hTV : T ≤ V := Submodule.span_le.mpr Set.inter_subset_right
    by_contra hne
    have hlt : T < V := lt_of_le_of_ne hTV hne
    obtain ⟨W, I, hTW, hWV, hIV, hWI_sup, hWI_inf, hdimW, hdimI⟩ :=
      exists_hyperplane_and_line_between hlt
    have hW_dim : Module.finrank R W = Module.finrank R L - r - 1 := by omega
    have hne0 := h W I hW_dim hdimI
    have h0mem : (0 : L) ∈ (S + (W : Set L)) ∩ (I : Set L) :=
      ⟨⟨0, h0, 0, W.zero_mem, add_zero 0⟩, I.zero_mem⟩
    have hex : ∃ i ∈ (S + (W : Set L)) ∩ (I : Set L), i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne0
      ext x
      exact ⟨fun hx ↦ hall x hx, fun hx ↦ hx ▸ h0mem⟩
    obtain ⟨i, ⟨⟨s, hsS, w, hwW, hsw⟩, hiI⟩, hi0⟩ := hex
    have hsV : s ∈ V := by
      have h1 : i - w = s := by
        change s + w = i at hsw
        rw [← hsw]
        abel_nf
      rw [← h1]
      exact V.sub_mem (hIV hiI) (hWV hwW)
    have hsW : s ∈ W := hTW (Submodule.subset_span ⟨hsS, hsV⟩)
    have hiW : i ∈ W := hsw ▸ W.add_mem hsW hwW
    have hibot : i ∈ W ⊓ I := ⟨hiW, hiI⟩
    rw [hWI_inf, Submodule.mem_bot] at hibot
    exact hi0 hibot

end DivisionRing

section Field

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L] [FiniteDimensional F L]

/-- Over a field `F`, when `r ≤ Module.finrank F L`, `IsCuttingBlockingSet F S r`
is equivalent to `Submodule.IsStrongBlockingSet (F := F) S r`. -/
theorem isCuttingBlockingSet_iff_isStrongBlockingSet {S : Set L} {r : ℕ}
    (hr : r ≤ Module.finrank F L) :
    IsCuttingBlockingSet F S r ↔ Submodule.IsStrongBlockingSet (F := F) S r := by
  rw [isCuttingBlockingSet_iff, Submodule.isStrongBlockingSet_iff]
  refine forall_congr' fun V ↦ ?_
  have hquot := Submodule.finrank_quotient_add_finrank V
  have hle : Module.finrank F V ≤ Module.finrank F L := Submodule.finrank_le V
  have hiff : Module.finrank F V = Module.finrank F L - r ↔ Module.finrank F (L ⧸ V) = r := by
    omega
  rw [hiff]

end Field

end CuttingBlockingSet


/-! ### Matrix rank factors $\delta_q(n, r)$ -/

section QDelta

/-- The full-rank matrix counting factor $\delta_q(n, r) = \prod_{i=0}^{r-1} (q^n - q^i)$
(equation (2.5)). -/
def qDelta (q : ℝ) (n r : ℕ) : ℝ :=
  ∏ i ∈ Finset.range r, (q ^ n - q ^ i)

/-- Definitional expansion of `qDelta`. -/
theorem qDelta_def (q : ℝ) (n r : ℕ) :
    qDelta q n r = ∏ i ∈ Finset.range r, (q ^ n - q ^ i) :=
  rfl

/-- `qDelta q n 0 = 1` for every `q : ℝ` and `n : ℕ`. -/
@[simp, grind =]
theorem qDelta_zero_right (q : ℝ) (n : ℕ) : qDelta q n 0 = 1 := by
  rw [qDelta_def, Finset.prod_range_zero]

/-- Step recurrence `qDelta q n (r + 1) = qDelta q n r * (q ^ n - q ^ r)`. -/
theorem qDelta_succ (q : ℝ) (n r : ℕ) :
    qDelta q n (r + 1) = qDelta q n r * (q ^ n - q ^ r) := by
  rw [qDelta_def, qDelta_def, Finset.prod_range_succ]

/-- `qDelta q n r = 0` whenever `n < r`. -/
theorem qDelta_eq_zero_of_lt (q : ℝ) {n r : ℕ} (h : n < r) : qDelta q n r = 0 := by
  rw [qDelta_def]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self (q ^ n))

/-- For `1 ≤ q` and all `n, r : ℕ`, `0 ≤ qDelta q n r`. -/
theorem qDelta_nonneg {q : ℝ} (hq : 1 ≤ q) (n r : ℕ) : 0 ≤ qDelta q n r := by
  rcases lt_or_ge n r with hlt | hle
  · rw [qDelta_eq_zero_of_lt q hlt]
  · rw [qDelta_def]
    refine Finset.prod_nonneg fun i hi ↦ ?_
    have hin : i ≤ n := (Finset.mem_range.mp hi).le.trans hle
    exact sub_nonneg.mpr (pow_le_pow_right₀ hq hin)

/-- For `1 < q` and `r ≤ n`, `0 < qDelta q n r`. -/
theorem qDelta_pos {q : ℝ} (hq : 1 < q) {n r : ℕ} (hr : r ≤ n) : 0 < qDelta q n r := by
  rw [qDelta_def]
  refine Finset.prod_pos fun i hi ↦ sub_pos.mpr ?_
  have hin : i < n := (Finset.mem_range.mp hi).trans_le hr
  exact pow_lt_pow_right₀ hq hin

/-- For `1 ≤ q` and all `n, r : ℕ`, `qDelta q n r ≤ q ^ (n * r)`. -/
theorem qDelta_le_pow {q : ℝ} (hq : 1 ≤ q) (n r : ℕ) : qDelta q n r ≤ q ^ (n * r) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  rcases lt_or_ge n r with hlt | hle
  · rw [qDelta_eq_zero_of_lt q hlt]
    exact pow_nonneg hq0 _
  · rw [qDelta_def]
    have hprod_le : ∀ k ≤ r, ∏ i ∈ Finset.range k, (q ^ n - q ^ i) ≤
        ∏ _i ∈ Finset.range k, q ^ n := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        refine mul_le_mul (ih (Nat.le_of_succ_le hk)) (sub_le_self _ (pow_nonneg hq0 k))
          (sub_nonneg.mpr (pow_le_pow_right₀ hq ((Nat.le_of_succ_le hk).trans hle)))
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hq0 n)
    calc ∏ i ∈ Finset.range r, (q ^ n - q ^ i)
        ≤ ∏ _i ∈ Finset.range r, q ^ n := hprod_le r le_rfl
      _ = q ^ (n * r) := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul]

end QDelta

/-! ### Finite-field subspace and matrix-rank enumeration -/

section FiniteFieldCounting

/-- Over a finite field `F` of cardinality `q = Fintype.card F`, the real cast of the number of
`r`-dimensional subspaces of `Fin n → F` equals `Real.realQBinom q n r`. -/
theorem natCard_finrank_eq_realQBinom {F : Type*} [Field F] [Fintype F] (n r : ℕ) :
    (Nat.card {V : Submodule F (Fin n → F) // Module.finrank F V = r} : ℝ) =
      Real.realQBinom (Fintype.card F) n r := by
  have hnat :
      Nat.card {V : Submodule F (Fin n → F) // Module.finrank F V = r} =
        qBinom (Fintype.card F) n r := by
    have h := Submodule.natCard_finrank_eq (F := F) (V := Fin n → F) r
    rwa [Module.finrank_fin_fun, Nat.card_eq_fintype_card (α := F)] at h
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  rw [hnat, qBinom_natCast, Real.realQBinom_natCast hq]

/-- Over a finite field `F` of cardinality `q = Fintype.card F`, the real cast of the number of
`m × n` matrices of rank `r` over `F` equals `qDelta q m r * Real.realQBinom q n r`. -/
theorem card_matrix_rank_eq {F : Type*} [Field F] [Fintype F] (m n r : ℕ) :
    (Fintype.card {M : Matrix (Fin m) (Fin n) F // M.rank = r} : ℝ) =
      qDelta (Fintype.card F) m r * Real.realQBinom (Fintype.card F) n r := by
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  rw [← Nat.card_eq_fintype_card, Matrix.natCard_fin_rank_eq,
    Matrix.rankCount_eq_prod_mul_qBinom, Nat.cast_mul, qBinom_natCast,
    ← Real.realQBinom_natCast hq]
  congr 1
  rcases lt_or_ge m r with hlt | hle
  · have hmem : m ∈ Finset.range r := Finset.mem_range.mpr hlt
    have hzero : ∏ i ∈ Finset.range r, (Fintype.card F ^ m - Fintype.card F ^ i) = 0 :=
      Finset.prod_eq_zero hmem (Nat.sub_self _)
    rw [hzero, Nat.cast_zero, qDelta_eq_zero_of_lt _ hlt]
  · rw [qDelta_def, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := (Finset.mem_range.mp hi).le.trans hle
    have hle_pow : Fintype.card F ^ i ≤ Fintype.card F ^ m :=
      Nat.pow_le_pow_right Fintype.card_pos him
    rw [Nat.cast_sub hle_pow, Nat.cast_pow, Nat.cast_pow]

/-- `Nat.card` counterpart of `card_matrix_rank_eq`. -/
theorem natCard_matrix_rank_eq {F : Type*} [Field F] [Fintype F] (m n r : ℕ) :
    (Nat.card {M : Matrix (Fin m) (Fin n) F // M.rank = r} : ℝ) =
      qDelta (Fintype.card F) m r * Real.realQBinom (Fintype.card F) n r := by
  rw [Nat.card_eq_fintype_card, card_matrix_rank_eq]

end FiniteFieldCounting

/-! ### Proposition 2.2: Weierstrass product lower bound and rank-sum upper bound -/

section ProductAndSumBounds

private lemma one_sub_inv_sub_lt_one {a : ℝ} (ha : 1 < a) :
    1 - a⁻¹ - a ^ (-2 : ℤ) + a ^ (-5 : ℤ) < 1 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have h1 : 1 < a ^ 4 := one_lt_pow₀ ha (by norm_num)
  have h2 : 0 < a ^ 3 := pow_pos ha0 3
  have hid : (1 : ℝ) - (1 - a⁻¹ - a ^ (-2 : ℤ) + a ^ (-5 : ℤ)) =
      (a ^ 4 + a ^ 3 - 1) / a ^ 5 := by
    rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl,
      show (5 : ℤ) = (5 : ℕ) from rfl, zpow_natCast, zpow_natCast]
    field_simp [ha0.ne']
    ring
  rw [← sub_pos, hid]
  exact div_pos (by linarith) (pow_pos ha0 5)

private lemma one_sub_inv_sub_lt_one_sub_inv {a : ℝ} (ha : 1 < a) :
    1 - a⁻¹ - a ^ (-2 : ℤ) + a ^ (-5 : ℤ) < 1 - a⁻¹ := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hpow : (a : ℝ) ^ 2 < a ^ 5 := pow_lt_pow_right₀ ha (by norm_num)
  have hdiff : (1 - a⁻¹) - (1 - a⁻¹ - a ^ (-2 : ℤ) + a ^ (-5 : ℤ)) =
      (a ^ 3 - 1) / a ^ 5 := by
    rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl,
      show (5 : ℤ) = (5 : ℕ) from rfl, zpow_natCast, zpow_natCast]
    field_simp [ha0.ne']
    ring
  rw [← sub_pos, hdiff]
  exact div_pos (sub_pos.mpr (one_lt_pow₀ ha (by norm_num))) (pow_pos ha0 5)

private lemma prod_Icc_three_gt {a : ℝ} (ha : 1 < a) (n : ℕ) :
    1 - a ^ (-2 : ℤ) / (a - 1) < ∏ i ∈ Finset.Icc 3 n, (1 - a ^ (-(i : ℤ))) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have ha_inv_lt : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have ha_inv_pos : 0 < a⁻¹ := inv_pos.mpr ha0
  have hweier : 1 - ∑ i ∈ Finset.Icc 3 n, a ^ (-(i : ℤ)) ≤
      ∏ i ∈ Finset.Icc 3 n, (1 - a ^ (-(i : ℤ))) := by
    refine Finset.one_sub_sum_le_prod_one_sub (fun i _ ↦ (zpow_pos ha0 _).le) (fun i hi ↦ ?_)
    have hi1 : (0 : ℤ) ≤ i := by
      have := (Finset.mem_Icc.mp hi).1
      omega
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ ha.le hi1)
  have hsum_lt : ∑ i ∈ Finset.Icc 3 n, a ^ (-(i : ℤ)) < a ^ (-2 : ℤ) / (a - 1) := by
    rcases lt_or_ge n 2 with hlt2 | hle2
    · have hemp : Finset.Icc 3 n = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      exact div_pos (zpow_pos ha0 _) ha1
    · have hgeom : ∑ i ∈ Finset.Icc 3 n, a ^ (-(i : ℤ)) =
          a ^ (-3 : ℤ) * ∑ j ∈ Finset.range (n - 2), (a⁻¹) ^ j := by
        have hbij : ∑ i ∈ Finset.Icc 3 n, a ^ (-(i : ℤ)) =
            ∑ j ∈ Finset.range (n - 2), a ^ (-((j + 3 : ℕ) : ℤ)) := by
          refine Finset.sum_bij (fun i _ ↦ i - 3) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_Icc] at hi
            rw [Finset.mem_range]
            omega
          · intro i₁ hi₁ i₂ hi₂ heq
            rw [Finset.mem_Icc] at hi₁ hi₂
            omega
          · intro j hj
            rw [Finset.mem_range] at hj
            exact ⟨j + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro i hi
            rw [Finset.mem_Icc] at hi
            congr 2
            omega
        rw [hbij, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ ha0.ne']
        congr 1
        omega
      have hgeom_sum : ∑ j ∈ Finset.range (n - 2), (a⁻¹) ^ j =
          (1 - (a⁻¹) ^ (n - 2)) / (1 - a⁻¹) := by
        rw [geom_sum_eq ha_inv_lt.ne]
        rw [← neg_div_neg_eq (1 - (a⁻¹) ^ (n - 2)) (1 - a⁻¹)]
        ring_nf
      have hgeom_lt : (1 - (a⁻¹) ^ (n - 2)) / (1 - a⁻¹) < 1 / (1 - a⁻¹) := by
        refine div_lt_div_of_pos_right ?_ (sub_pos.mpr ha_inv_lt)
        linarith [pow_pos ha_inv_pos (n - 2)]
      have hbound : a ^ (-3 : ℤ) * (1 / (1 - a⁻¹)) = a ^ (-2 : ℤ) / (a - 1) := by
        rw [zpow_neg, zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl,
          show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, zpow_natCast]
        field_simp [ha0.ne', ha1.ne']
      rw [hgeom, hgeom_sum]
      calc a ^ (-3 : ℤ) * ((1 - (a⁻¹) ^ (n - 2)) / (1 - a⁻¹))
          < a ^ (-3 : ℤ) * (1 / (1 - a⁻¹)) := mul_lt_mul_of_pos_left hgeom_lt (zpow_pos ha0 _)
        _ = a ^ (-2 : ℤ) / (a - 1) := hbound
  exact (sub_lt_sub_left hsum_lt 1).trans_le hweier

/-- For any `a > 1` and `n : ℕ`,
`1 - a⁻¹ - a ^ (-2 : ℤ) < 1 - a⁻¹ - a ^ (-2 : ℤ) + a ^ (-5 : ℤ)` and
`1 - a⁻¹ - a ^ (-2 : ℤ) + a ^ (-5 : ℤ) < ∏ i ∈ Finset.Icc 1 n, (1 - a ^ (-(i : ℤ)))`. -/
theorem one_sub_inv_sub_lt_prod_one_sub_zpow {a : ℝ} (ha : 1 < a) (n : ℕ) :
    1 - a⁻¹ - a ^ (-2 : ℤ) < 1 - a⁻¹ - a ^ (-2 : ℤ) + a ^ (-5 : ℤ) ∧
      1 - a⁻¹ - a ^ (-2 : ℤ) + a ^ (-5 : ℤ) < ∏ i ∈ Finset.Icc 1 n, (1 - a ^ (-(i : ℤ))) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  refine ⟨lt_add_of_pos_right _ (zpow_pos ha0 (-5)), ?_⟩
  rcases lt_or_ge n 2 with hlt2 | hle2
  · interval_cases n
    · rw [Finset.Icc_eq_empty (by decide), Finset.prod_empty]
      exact one_sub_inv_sub_lt_one ha
    · rw [Finset.Icc_self, Finset.prod_singleton]
      have h1 : a ^ (-(1 : ℕ) : ℤ) = a⁻¹ := by rw [Nat.cast_one, zpow_neg_one]
      rw [h1]
      exact one_sub_inv_sub_lt_one_sub_inv ha
  · have hsplit : Finset.Icc 1 n = insert 1 (insert 2 (Finset.Icc 3 n)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h12_pos : 0 < (1 - a⁻¹) * (1 - a ^ (-2 : ℤ)) := by
      refine mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ ha)) ?_
      rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha (by norm_num)))
    have halg : (1 - a⁻¹) * (1 - a ^ (-2 : ℤ)) * (1 - a ^ (-2 : ℤ) / (a - 1)) =
        1 - a⁻¹ - a ^ (-2 : ℤ) + a ^ (-5 : ℤ) := by
      rw [zpow_neg, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl,
        show (5 : ℤ) = (5 : ℕ) from rfl, zpow_natCast, zpow_natCast]
      field_simp [ha0.ne', ha1.ne']
      ring
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have h1 : (1 - a ^ (-(1 : ℕ) : ℤ)) = 1 - a⁻¹ := by
      have h1' : a ^ (-(1 : ℕ) : ℤ) = a⁻¹ := by rw [Nat.cast_one, zpow_neg_one]
      rw [h1']
    have h2 : (1 - a ^ (-(2 : ℕ) : ℤ)) = 1 - a ^ (-2 : ℤ) := rfl
    rw [h1, h2]
    calc 1 - a⁻¹ - a ^ (-2 : ℤ) + a ^ (-5 : ℤ)
        = (1 - a⁻¹) * (1 - a ^ (-2 : ℤ)) * (1 - a ^ (-2 : ℤ) / (a - 1)) := halg.symm
      _ < (1 - a⁻¹) * (1 - a ^ (-2 : ℤ)) * ∏ i ∈ Finset.Icc 3 n, (1 - a ^ (-(i : ℤ))) :=
          mul_lt_mul_of_pos_left (prod_Icc_three_gt ha n) h12_pos
      _ = (1 - a⁻¹) * ((1 - a ^ (-2 : ℤ)) * ∏ i ∈ Finset.Icc 3 n, (1 - a ^ (-(i : ℤ)))) := by
          rw [mul_assoc]

private lemma gt_one_and_sq_sub_sub_one_pos {a : ℝ} (ha : (1 + Real.sqrt 5) / 2 < a) :
    1 < a ∧ 0 < a ^ 2 - a - 1 := by
  have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have ha1 : 1 < a := by linarith
  have h2a : Real.sqrt 5 < 2 * a - 1 := by linarith
  have hsq : 5 < (2 * a - 1) ^ 2 := by
    calc (5 : ℝ) = (Real.sqrt 5) ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ < (2 * a - 1) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg 5]) h2a
  have hquad : 0 < a ^ 2 - a - 1 := by linarith
  exact ⟨ha1, hquad⟩

private lemma realQBinom_lt_pow_mul_inv {a : ℝ} (ha : (1 + Real.sqrt 5) / 2 < a) {n t : ℕ}
    (ht : t ≤ n) :
    Real.realQBinom a n t < a ^ (t * (n - t)) * (a ^ 2 / (a ^ 2 - a - 1)) := by
  obtain ⟨ha1, hquad⟩ := gt_one_and_sq_sub_sub_one_pos ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hden_eq : 1 - a⁻¹ - a ^ (-2 : ℤ) = (a ^ 2 - a - 1) / a ^ 2 := by
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]
    field_simp [ha0.ne']
  have hden_pos : 0 < 1 - a⁻¹ - a ^ (-2 : ℤ) := by
    rw [hden_eq]
    exact div_pos hquad (pow_pos ha0 2)
  have hinv_eq : (1 - a⁻¹ - a ^ (-2 : ℤ))⁻¹ = a ^ 2 / (a ^ 2 - a - 1) := by
    rw [hden_eq, inv_div]
  have hprod_den_pos : 0 < ∏ j ∈ Finset.range t, (1 - a⁻¹ ^ (j + 1)) := by
    refine Finset.prod_pos fun j _ ↦ sub_pos.mpr ?_
    exact pow_lt_one₀ (inv_pos.mpr ha0).le (inv_lt_one_of_one_lt₀ ha1) (Nat.succ_ne_zero j)
  have hprod_num_le : ∏ j ∈ Finset.range t, (1 - a⁻¹ ^ (n - j)) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · have hpow : a⁻¹ ^ (n - j) ≤ 1 :=
        pow_le_one₀ (inv_pos.mpr ha0).le (inv_lt_one_of_one_lt₀ ha1).le
      linarith
    · linarith [pow_nonneg (inv_pos.mpr ha0).le (n - j)]
  have hprod_den_eq : ∏ j ∈ Finset.range t, (1 - a⁻¹ ^ (j + 1)) =
      ∏ i ∈ Finset.Icc 1 t, (1 - a ^ (-(i : ℤ))) := by
    refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ heq
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rw [zpow_neg, show ((j + 1 : ℕ) : ℤ) = (j + 1 : ℕ) from rfl, zpow_natCast, inv_pow]
  have hlower : 1 - a⁻¹ - a ^ (-2 : ℤ) < ∏ j ∈ Finset.range t, (1 - a⁻¹ ^ (j + 1)) := by
    rw [hprod_den_eq]
    have h := one_sub_inv_sub_lt_prod_one_sub_zpow ha1 t
    exact h.1.trans h.2
  rw [Real.realQBinom_natCast ha1, qBinom_eq_pow_mul_prod_div_prod ha1 ht]
  calc a ^ (t * (n - t)) * (∏ j ∈ Finset.range t, (1 - a⁻¹ ^ (n - j))) /
        (∏ j ∈ Finset.range t, (1 - a⁻¹ ^ (j + 1)))
      ≤ a ^ (t * (n - t)) * 1 / (∏ j ∈ Finset.range t, (1 - a⁻¹ ^ (j + 1))) := by
        apply div_le_div_of_nonneg_right _ hprod_den_pos.le
        exact mul_le_mul_of_nonneg_left hprod_num_le (pow_nonneg ha0.le _)
    _ = a ^ (t * (n - t)) * (∏ j ∈ Finset.range t, (1 - a⁻¹ ^ (j + 1)))⁻¹ := by
        rw [mul_one, div_eq_mul_inv]
    _ < a ^ (t * (n - t)) * (1 - a⁻¹ - a ^ (-2 : ℤ))⁻¹ := by
        refine mul_lt_mul_of_pos_left ?_ (pow_pos ha0 _)
        exact inv_strictAnti₀ hden_pos hlower
    _ = a ^ (t * (n - t)) * (a ^ 2 / (a ^ 2 - a - 1)) := by
        rw [hinv_eq]

private lemma mul_add_sub_strictMono {m n i j : ℕ} (hij : i < j) (hjm : j ≤ m) (hjn : j ≤ n) :
    i * (m + n - i) < j * (m + n - j) := by
  zify [show i ≤ m + n by omega, show j ≤ m + n by omega]
  have h1 : (0 : ℤ) < (j : ℤ) - i := by omega
  have h2 : (0 : ℤ) < (m : ℤ) + n - i - j := by omega
  nlinarith

/-- For any real `a > (1 + Real.sqrt 5) / 2` and `m, n, h : ℕ` with `1 ≤ h` and `h ≤ min m n`,
`a ^ (-((h : ℤ) * ((m : ℤ) + n - h))) *
    ∑ i ∈ Finset.range (h + 1), qDelta a m i * Real.realQBinom a n i
  < 1 / ((a - 1) * (a ^ 2 - a - 1) * a ^ ((m : ℤ) + n - 2 * h - 2)) + a ^ 2 / (a ^ 2 - a - 1)`.
-/
theorem zpow_mul_sum_qDelta_mul_realQBinom_lt {a : ℝ} (ha : (1 + Real.sqrt 5) / 2 < a)
    {m n h : ℕ} (hh1 : 1 ≤ h) (hhmn : h ≤ min m n) :
    a ^ (-((h : ℤ) * ((m : ℤ) + n - h))) *
        (∑ i ∈ Finset.range (h + 1), qDelta a m i * Real.realQBinom a n i) <
      1 / ((a - 1) * (a ^ 2 - a - 1) * a ^ ((m : ℤ) + n - 2 * h - 2)) +
        a ^ 2 / (a ^ 2 - a - 1) := by
  obtain ⟨ha1, hquad⟩ := gt_one_and_sq_sub_sub_one_pos ha
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hhm : h ≤ m := hhmn.trans (min_le_left m n)
  have hhn : h ≤ n := hhmn.trans (min_le_right m n)
  have hC_pos : 0 < a ^ 2 / (a ^ 2 - a - 1) := div_pos (pow_pos ha0 2) hquad
  have hsum1 :
      ∑ i ∈ Finset.range (h + 1), qDelta a m i * Real.realQBinom a n i <
        (∑ i ∈ Finset.range (h + 1), a ^ (i * (m + n - i))) * (a ^ 2 / (a ^ 2 - a - 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos h)⟩ fun i hi ↦ ?_
    have hih : i ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have him : i ≤ m := hih.trans hhm
    have hin : i ≤ n := hih.trans hhn
    have hdelta_pos : 0 < qDelta a m i := qDelta_pos ha1 him
    have hdelta_le : qDelta a m i ≤ a ^ (m * i) := qDelta_le_pow ha1.le m i
    have hqbin_lt : Real.realQBinom a n i < a ^ (i * (n - i)) * (a ^ 2 / (a ^ 2 - a - 1)) :=
      realQBinom_lt_pow_mul_inv ha hin
    have hexp : m * i + i * (n - i) = i * (m + n - i) := by
      zify [hin, show i ≤ m + n by omega]
      ring
    calc qDelta a m i * Real.realQBinom a n i
        < qDelta a m i * (a ^ (i * (n - i)) * (a ^ 2 / (a ^ 2 - a - 1))) :=
          mul_lt_mul_of_pos_left hqbin_lt hdelta_pos
      _ ≤ a ^ (m * i) * (a ^ (i * (n - i)) * (a ^ 2 / (a ^ 2 - a - 1))) :=
          mul_le_mul_of_nonneg_right hdelta_le
            (mul_nonneg (pow_nonneg ha0.le _) hC_pos.le)
      _ = a ^ (i * (m + n - i)) * (a ^ 2 / (a ^ 2 - a - 1)) := by
          rw [← mul_assoc, ← pow_add, hexp]
  have hprefix_le :
      ∑ i ∈ Finset.range h, a ^ (i * (m + n - i)) ≤
        ∑ s ∈ Finset.range ((h - 1) * (m + n - h + 1) + 1), a ^ s := by
    have hinj : ∀ i₁ ∈ Finset.range h, ∀ i₂ ∈ Finset.range h,
        i₁ * (m + n - i₁) = i₂ * (m + n - i₂) → i₁ = i₂ := by
      intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_range] at hi₁ hi₂
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · exact absurd heq (mul_add_sub_strictMono hlt (hi₂.le.trans hhm) (hi₂.le.trans hhn)).ne
      · rfl
      · exact absurd heq.symm
          (mul_add_sub_strictMono hgt (hi₁.le.trans hhm) (hi₁.le.trans hhn)).ne
    have himg :
        ∑ i ∈ Finset.range h, a ^ (i * (m + n - i)) =
          ∑ s ∈ (Finset.range h).image (fun i ↦ i * (m + n - i)), a ^ s :=
      (Finset.sum_image hinj).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ ↦ (pow_pos ha0 s).le)
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_range] at hi ⊢
    have hi_le : i ≤ h - 1 := by omega
    rcases eq_or_lt_of_le hi_le with rfl | hlt
    · have hmn : m + n - (h - 1) = m + n - h + 1 := by omega
      rw [hmn]
      omega
    · have hlt2 := mul_add_sub_strictMono hlt (by omega : h - 1 ≤ m) (by omega : h - 1 ≤ n)
      have hmn : m + n - (h - 1) = m + n - h + 1 := by omega
      rw [hmn] at hlt2
      omega
  have hgeom_lt :
      ∑ s ∈ Finset.range ((h - 1) * (m + n - h + 1) + 1), a ^ s <
        a ^ ((h - 1) * (m + n - h + 1) + 1) / (a - 1) := by
    rw [geom_sum_eq ha1.ne']
    have hneg : a ^ ((h - 1) * (m + n - h + 1) + 1) - 1 <
        a ^ ((h - 1) * (m + n - h + 1) + 1) := by linarith
    exact div_lt_div_of_pos_right hneg (sub_pos.mpr ha1)
  have hsum2 :
      ∑ i ∈ Finset.range (h + 1), a ^ (i * (m + n - i)) <
        a ^ ((h - 1) * (m + n - h + 1) + 1) / (a - 1) + a ^ (h * (m + n - h)) := by
    rw [Finset.sum_range_succ]
    linarith [hprefix_le.trans_lt hgeom_lt]
  have hscale_pos : 0 < a ^ (-((h : ℤ) * ((m : ℤ) + n - h))) := zpow_pos ha0 _
  have hcomb :
      a ^ (-((h : ℤ) * ((m : ℤ) + n - h))) *
          (∑ i ∈ Finset.range (h + 1), qDelta a m i * Real.realQBinom a n i) <
        a ^ (-((h : ℤ) * ((m : ℤ) + n - h))) *
          ((a ^ ((h - 1) * (m + n - h + 1) + 1) / (a - 1) + a ^ (h * (m + n - h))) *
            (a ^ 2 / (a ^ 2 - a - 1))) := by
    refine mul_lt_mul_of_pos_left (hsum1.trans ?_) hscale_pos
    exact mul_lt_mul_of_pos_right hsum2 hC_pos
  have hrhs :
      a ^ (-((h : ℤ) * ((m : ℤ) + n - h))) *
          ((a ^ ((h - 1) * (m + n - h + 1) + 1) / (a - 1) + a ^ (h * (m + n - h))) *
            (a ^ 2 / (a ^ 2 - a - 1))) =
        1 / ((a - 1) * (a ^ 2 - a - 1) * a ^ ((m : ℤ) + n - 2 * h - 2)) +
          a ^ 2 / (a ^ 2 - a - 1) := by
    have hterm1 :
        a ^ (-((h : ℤ) * ((m : ℤ) + n - h))) *
            (a ^ ((h - 1) * (m + n - h + 1) + 1) / (a - 1) * (a ^ 2 / (a ^ 2 - a - 1))) =
          1 / ((a - 1) * (a ^ 2 - a - 1) * a ^ ((m : ℤ) + n - 2 * h - 2)) := by
      have hexp1 :
          -((h : ℤ) * ((m : ℤ) + n - h)) + (((h - 1) * (m + n - h + 1) + 1 : ℕ) : ℤ) + 2 =
            -(((m : ℤ) + n - 2 * h - 2)) := by
        zify [show 1 ≤ h by omega, show h ≤ m + n by omega]
        ring
      have hpow_z : a ^ (-((h : ℤ) * ((m : ℤ) + n - h))) *
          a ^ ((h - 1) * (m + n - h + 1) + 1) * a ^ 2 =
          (a ^ ((m : ℤ) + n - 2 * h - 2))⁻¹ := by
        rw [← zpow_natCast a ((h - 1) * (m + n - h + 1) + 1), ← zpow_natCast a 2,
          ← zpow_add₀ ha0.ne', ← zpow_add₀ ha0.ne', ← zpow_neg]
        congr 1
      calc a ^ (-((h : ℤ) * ((m : ℤ) + n - h))) *
            (a ^ ((h - 1) * (m + n - h + 1) + 1) / (a - 1) * (a ^ 2 / (a ^ 2 - a - 1)))
          = (a ^ (-((h : ℤ) * ((m : ℤ) + n - h))) *
              a ^ ((h - 1) * (m + n - h + 1) + 1) * a ^ 2) / ((a - 1) * (a ^ 2 - a - 1)) := by
            rw [div_mul_div_comm]; ring
        _ = (a ^ ((m : ℤ) + n - 2 * h - 2))⁻¹ / ((a - 1) * (a ^ 2 - a - 1)) := by rw [hpow_z]
        _ = 1 / ((a - 1) * (a ^ 2 - a - 1) * a ^ ((m : ℤ) + n - 2 * h - 2)) := by
            rw [div_eq_mul_inv, one_div, ← mul_inv, mul_comm (a ^ ((m : ℤ) + n - 2 * h - 2))]
    have hterm2 :
        a ^ (-((h : ℤ) * ((m : ℤ) + n - h))) *
            (a ^ (h * (m + n - h)) * (a ^ 2 / (a ^ 2 - a - 1))) =
          a ^ 2 / (a ^ 2 - a - 1) := by
      have hexp2 : -((h : ℤ) * ((m : ℤ) + n - h)) + ((h * (m + n - h) : ℕ) : ℤ) = 0 := by
        have hmn : ((m + n - h : ℕ) : ℤ) = (m : ℤ) + n - h := by omega
        push_cast
        rw [hmn]
        ring
      have hcancel : a ^ (-((h : ℤ) * ((m : ℤ) + n - h))) * a ^ (h * (m + n - h)) = 1 := by
        rw [← zpow_natCast a (h * (m + n - h)), ← zpow_add₀ ha0.ne', hexp2, zpow_zero]
      rw [← mul_assoc, hcancel, one_mul]
    rw [add_mul, mul_add, hterm1, hterm2]
  exact hrhs ▸ hcomb

end ProductAndSumBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Positive non-vacuity witness for cutting $1$-blocking sets: the three nonzero vectors in
`Fin 2 → ZMod 2` form a cutting $1$-blocking set. -/
theorem isCuttingBlockingSet_zmod_two_fin_two_witness :
    IsCuttingBlockingSet (ZMod 2)
      ({v : Fin 2 → ZMod 2 | v ≠ 0} : Set (Fin 2 → ZMod 2)) 1 := by
  intro V hV
  rw [Module.finrank_fin_fun] at hV
  obtain ⟨v, hv0, hvspan⟩ := finrank_eq_one_iff'.mp hV
  have hvne : (v : Fin 2 → ZMod 2) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_right) fun x hx ↦ ?_
  obtain ⟨a, ha⟩ := hvspan ⟨x, hx⟩
  have hxeq : x = a • (v : Fin 2 → ZMod 2) := (congrArg Subtype.val ha).symm
  rw [hxeq]
  exact Submodule.smul_mem _ a (Submodule.subset_span ⟨hvne, v.2⟩)

/-- Negative sharpness witness for cutting $1$-blocking sets: the standard basis
`{Pi.single 0 1, Pi.single 1 1}` in `Fin 2 → ZMod 2` is not a cutting $1$-blocking set. -/
theorem not_isCuttingBlockingSet_zmod_two_fin_two_witness :
    ¬ IsCuttingBlockingSet (ZMod 2)
      ({Pi.single (0 : Fin 2) (1 : ZMod 2), Pi.single (1 : Fin 2) (1 : ZMod 2)} :
        Set (Fin 2 → ZMod 2)) 1 := by
  intro hcut
  let v : Fin 2 → ZMod 2 := fun _ ↦ 1
  let V : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {v}
  have hv0 : v ≠ 0 := fun h ↦ by have := congrFun h 0; simp [v] at this
  have hdim : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) (Fin 2 → ZMod 2) - 1 := by
    rw [finrank_span_singleton hv0, Module.finrank_fin_fun]
  have hempty :
      ({Pi.single (0 : Fin 2) (1 : ZMod 2), Pi.single (1 : Fin 2) (1 : ZMod 2)} :
        Set (Fin 2 → ZMod 2)) ∩ (V : Set (Fin 2 → ZMod 2)) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, SetLike.mem_coe,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) hxV
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxV
      have h0 := congrFun ha 0
      have h1 := congrFun ha 1
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.single_apply, v] at h0 h1
      exact zero_ne_one (h1.symm.trans h0)
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxV
      have h0 := congrFun ha 0
      have h1 := congrFun ha 1
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, Pi.single_apply, v] at h0 h1
      exact zero_ne_one (h0.symm.trans h1)
  have hspan := hcut V hdim
  rw [hempty, Submodule.span_empty] at hspan
  have hvV : v ∈ V := Submodule.subset_span rfl
  rw [← hspan, Submodule.mem_bot] at hvV
  exact hv0 hvV

/-- Concrete enumeration witness over `ZMod 2`: the number of `2 × 2` binary matrices of rank `1`
is `qDelta 2 2 1 * Real.realQBinom 2 2 1 = 9`. -/
theorem card_matrix_fin_two_zmod_two_rank_one_witness :
    (Fintype.card {M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M.rank = 1} : ℝ) = 9 := by
  rw [card_matrix_rank_eq, ZMod.card, Real.realQBinom_natCast (by norm_num), qBinom_one_right]
  norm_num [qDelta_def, Finset.prod_range_one]

/-- Concrete analytic rank-sum witness at `a = 2`, `m = 2`, `n = 2`, `h = 1`:
`2 > (1 + √5) / 2` and the rank-weight sum inequality holds strictly (`5 < 10`). -/
theorem zpow_mul_sum_qDelta_mul_realQBinom_two_witness :
    (1 + Real.sqrt 5) / 2 < (2 : ℝ) ∧
      (2 : ℝ) ^ (-((1 : ℤ) * ((2 : ℤ) + 2 - 1))) *
          (∑ i ∈ Finset.range 2, qDelta (2 : ℝ) 2 i * Real.realQBinom (2 : ℝ) 2 i) <
        1 / ((2 - 1) * ((2 : ℝ) ^ 2 - 2 - 1) * (2 : ℝ) ^ ((2 : ℤ) + 2 - 2 * 1 - 2)) +
          (2 : ℝ) ^ 2 / ((2 : ℝ) ^ 2 - 2 - 1) := by
  have ha : (1 + Real.sqrt 5) / 2 < (2 : ℝ) := by
    have hsqrt : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  exact ⟨ha, zpow_mul_sum_qDelta_mul_realQBinom_lt ha (m := 2) (n := 2) (h := 1) le_rfl (by omega)⟩

end Witnesses

end Papers.arxiv_2408_15592
