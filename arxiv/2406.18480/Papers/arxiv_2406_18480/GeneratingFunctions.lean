module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine H. Cossaboom, "Hook length biases
   for self-conjugate partitions and partitions with distinct odd parts", arXiv:2406.18480,
   https://arxiv.org/abs/2406.18480, DOI: https://doi.org/10.1016/j.jnt.2025.02.002. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2406_18480.HookDefs

/-!
# Generating Functions for Hook-Length Multiplicities in Odd-Distinct Partitions

This module proves the combinatorial 4-region generating-function formulas for cells of prescribed
arm, leg, and coarm lengths in partitions into distinct odd parts, and deduces both the analytic
(on the open unit disk `‖q‖ < 1`) and formal power series (in `PowerSeries.WithPiTopology` over
any Hausdorff field) versions of the repaired generating-function formula for $B_t^*(q)$.

## Main declarations

- **Subset-sum identity for Gaussian $q$-binomials**: `qBinom_powersetCard_sum`.
- **Auxiliary $q$-Pochhammer series $F_{a,b,c}(q)$**: `Fabc`, `Fabc_def`,
  `qPochhammer_neg_pow_ne_zero`, `norm_qPochhammer_neg_pow_ge`, `summable_Fabc_term`,
  `FabcSeries`, `FabcSeries_def`.
- **Arm--leg--coarm statistics and 4-region decomposition**: `oddDistinctArmLegCoarmCount`,
  `oddDistinctArmLegCoarmSeries`, `oddDistinctArmLegCoarmGenFun`,
  `oddDistinctArmLegCoarmCount_eq_card_finset`, `oddDistinctArmLegCoarmCount_eq_zero_of_odd_add`,
  `qPochhammer_mul_oddDistinctArmLegCoarmSeries_even`,
  `qPochhammer_mul_oddDistinctArmLegCoarmSeries_odd`,
  `summable_oddDistinctArmLegCoarmCount_mul_pow`,
  `oddDistinctArmLegCoarmGenFun_even`, `oddDistinctArmLegCoarmGenFun_odd`.
- **Repaired generating-function formulas for $B_t^*(q)$ and $L_t(q) = B_t^*(q) / \xi(q)$**:
  `oddDistinctHookGenFun_eq_even`, `oddDistinctHookGenFun_eq_odd`,
  `oddDistinctHookRatio_eq_even`, `oddDistinctHookRatio_eq_odd`,
  `oddDistinctHookSeries_eq_even`, `oddDistinctHookSeries_eq_odd`.

## Source correspondence

Source file: `main.tex`:
- Four-region generating functions $F(2j', \ell, 2m'; q)$ and $F(2j' + 1, \ell, 2m' + 1; q)$
  (L469–483): `oddDistinctArmLegCoarmCount`, `oddDistinctArmLegCoarmSeries`,
  `oddDistinctArmLegCoarmGenFun`, `qPochhammer_mul_oddDistinctArmLegCoarmSeries_even`,
  `qPochhammer_mul_oddDistinctArmLegCoarmSeries_odd`, `oddDistinctArmLegCoarmGenFun_even`,
  `oddDistinctArmLegCoarmGenFun_odd`.
- Auxiliary series $F_{a,b,c}(q)$ (L519): `Fabc`, `Fabc_def`, `qPochhammer_neg_pow_ne_zero`,
  `summable_Fabc_term`, `FabcSeries`, `FabcSeries_def`.
- `\label{bgenfun}` (L266–278; proof L486–497; asymptotic reformulation L520–528): repaired
  analytic forms `oddDistinctHookGenFun_eq_even`, `oddDistinctHookGenFun_eq_odd`,
  `oddDistinctHookRatio_eq_even`, `oddDistinctHookRatio_eq_odd`, and repaired formal power series
  forms `oddDistinctHookSeries_eq_even`, `oddDistinctHookSeries_eq_odd`.

## Formalization Notes

In `\label{bgenfun}` (L266–278, proof L488–496), two classes of algebraic typos occur in the source:
1. In the theorem statement (L268–269, L274–275), the finite $q$-Pochhammer denominators were
   printed as `(-q^{m+1}; q^2)_...` and `(-q^{m+2}; q^2)_...` instead of `(-q^{2m+1}; q^2)_...`
   and `(-q^{2m+3}; q^2)_...` (matching the proof in L488–496 and `F_{a,b,c}` in L519).
2. In both the statement and proof (L268, L269, L274; L488, L489, L495), three of the four leading
   $q$-exponents had linear-term errors: `t + 4k^2 + 4k`, `t + 4k^2 + 4k + 1`, and
   `t + 4k^2 - 4k` instead of the exact values `t + 4k^2 + 2k`, `t + 4k^2 + 2k + 1`, and
   `t + 4k^2 - 2k`.
This module proves the exact repaired identities (in both analytic and formal power series forms).
-/

@[expose] public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2406_18480

/-! ### Subset-Sum Identity for Gaussian $q$-Binomial Coefficients -/

private theorem two_mul_choose_half (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  have hev : Even (k * (k - 1)) := by
    cases k with | zero => simp | succ m => simpa [mul_comm] using Nat.even_mul_succ_self m
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)

private theorem tri_succ_eq (k : ℕ) : (k + 1) * k / 2 = k + k * (k - 1) / 2 := by
  have h1 := two_mul_choose_half (k + 1); have h2 := two_mul_choose_half k
  have h3 : (k + 1) * k = 2 * k + k * (k - 1) := by
    cases k with | zero => simp | succ m => simp only [Nat.add_sub_cancel]; ring
  omega

/-- Subset-sum representation of the Gaussian $q$-binomial coefficient over any commutative
semiring `R`:
`∑ T ∈ (Finset.range n).powersetCard k, q ^ (∑ c ∈ T, c) = q ^ (k * (k - 1) / 2) * qBinom q n k`. -/
theorem qBinom_powersetCard_sum {R : Type*} [CommSemiring R] (q : R) (n k : ℕ) :
    ∑ T ∈ (Finset.range n).powersetCard k, q ^ (∑ c ∈ T, c) =
      q ^ (k * (k - 1) / 2) * QAnalogue.qBinom q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Finset.range_zero, QAnalogue.qBinom_zero_left_succ, mul_zero]
      exact Finset.sum_eq_zero fun T hT ↦ by
        have h1 := (Finset.mem_powersetCard.mp hT).2
        have h2 := Finset.card_le_card (Finset.mem_powersetCard.mp hT).1
        simp only [Finset.card_empty] at h2; omega
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_or_ge n k with hlt | hle
      · rw [QAnalogue.qBinom_eq_zero_of_lt q (Nat.succ_lt_succ hlt), mul_zero]
        exact Finset.sum_eq_zero fun T hT ↦ by
          have h1 := (Finset.mem_powersetCard.mp hT).2
          have h2 := Finset.card_le_card (Finset.mem_powersetCard.mp hT).1
          rw [Finset.card_range] at h2; omega
      · rw [Finset.range_add_one,
          Finset.powersetCard_succ_insert (Finset.notMem_range_self (n := n)), Finset.sum_union]
        · rw [ih (k + 1), Finset.sum_image]
          · have hshift :
                ∑ T ∈ (Finset.range n).powersetCard k, q ^ (∑ c ∈ insert n T, c) =
                  q ^ n * ∑ T ∈ (Finset.range n).powersetCard k, q ^ (∑ c ∈ T, c) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun T hT ↦ ?_
              have hnT : n ∉ T := fun hn ↦
                Finset.notMem_range_self ((Finset.mem_powersetCard.mp hT).1 hn)
              rw [Finset.sum_insert hnT, pow_add]
            have hexp : n + k * (k - 1) / 2 = (k + 1) * k / 2 + (n - k) := by
              have := tri_succ_eq k; omega
            rw [hshift, ih k, QAnalogue.qBinom_succ_succ', mul_add, ← mul_assoc, ← mul_assoc,
              ← pow_add, ← pow_add, Nat.add_sub_cancel, hexp]
          · intro T₁ hT₁ T₂ hT₂ heq
            have h1 : n ∉ T₁ := fun hn ↦
              Finset.notMem_range_self ((Finset.mem_powersetCard.mp hT₁).1 hn)
            have h2 : n ∉ T₂ := fun hn ↦
              Finset.notMem_range_self ((Finset.mem_powersetCard.mp hT₂).1 hn)
            rw [← Finset.erase_insert h1, heq, Finset.erase_insert h2]
        · refine Finset.disjoint_left.mpr fun T hT₁ hT₂ ↦ ?_
          obtain ⟨T', _, rfl⟩ := Finset.mem_image.mp hT₂
          exact Finset.notMem_range_self ((Finset.mem_powersetCard.mp hT₁).1
            (Finset.mem_insert_self n T'))

/-! ### The Auxiliary Series $F_{a,b,c}(q)$ -/

/-- The auxiliary $q$-series
$F_{a,b,c}(q) = \sum_{m \ge 0} \frac{q^{a m}}{(-q^{2m + b}; q^2)_c}$ on `ℂ`. -/
noncomputable def Fabc (a b c : ℕ) (q : ℂ) : ℂ :=
  ∑' m : ℕ, q ^ (a * m) / TauCeti.qPochhammer (-q ^ (2 * m + b)) (q ^ 2) c

/-- Explicit unfolding of `Fabc a b c q`. -/
theorem Fabc_def (a b c : ℕ) (q : ℂ) :
    Fabc a b c q =
      ∑' m : ℕ, q ^ (a * m) / TauCeti.qPochhammer (-q ^ (2 * m + b)) (q ^ 2) c := rfl

/-- Uniform lower bound `(1 - ‖q‖) ^ c ≤ ‖(-q ^ (2 * m + b); q ^ 2)_c‖` for `1 ≤ b` and
`‖q‖ < 1`. -/
theorem norm_qPochhammer_neg_pow_ge {b : ℕ} (hb : 1 ≤ b) (m c : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (1 - ‖q‖) ^ c ≤ ‖TauCeti.qPochhammer (-q ^ (2 * m + b)) (q ^ 2) c‖ := by
  rw [TauCeti.qPochhammer_def, norm_prod]
  calc
    (1 - ‖q‖) ^ c = ∏ _k ∈ Finset.range c, (1 - ‖q‖) := by simp
    _ ≤ ∏ k ∈ Finset.range c, ‖1 - (-q ^ (2 * m + b)) * (q ^ 2) ^ k‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun k _ ↦ ?_
      have htri := norm_sub_norm_le (1 : ℂ) ((-q ^ (2 * m + b)) * (q ^ 2) ^ k)
      have hpow : ‖(-q ^ (2 * m + b)) * (q ^ 2) ^ k‖ ≤ ‖q‖ := by
        rw [norm_mul, norm_neg, norm_pow, norm_pow, norm_pow, ← pow_mul, ← pow_add]
        have h1 : 1 ≤ 2 * m + b + 2 * k := by omega
        exact (pow_le_pow_of_le_one (norm_nonneg q) hq.le h1).trans_eq (pow_one _)
      rw [norm_one] at htri; linarith

/-- For `1 ≤ b` and `‖q‖ < 1`, the finite $q$-Pochhammer denominator `(-q ^ (2 * m + b); q ^ 2)_c`
is nonzero for all `m, c : ℕ`. -/
theorem qPochhammer_neg_pow_ne_zero {b : ℕ} (hb : 1 ≤ b) (m c : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammer (-q ^ (2 * m + b)) (q ^ 2) c ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (pow_pos (by linarith) c) (norm_qPochhammer_neg_pow_ge hb m c hq))

/-- For `1 ≤ a`, `1 ≤ b`, and `‖q‖ < 1`, the defining series of `Fabc a b c q` is summable. -/
theorem summable_Fabc_term {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (c : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ q ^ (a * m) / TauCeti.qPochhammer (-q ^ (2 * m + b)) (q ^ 2) c := by
  have hqa : ‖q‖ ^ a < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hgeom : Summable fun m : ℕ ↦ ((‖q‖ ^ a) ^ m) * ((1 - ‖q‖) ^ c)⁻¹ :=
    (summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) a) hqa).mul_right _
  refine Summable.of_norm_bounded hgeom fun m ↦ ?_
  rw [norm_div, norm_pow, pow_mul, div_eq_mul_inv]
  have hpos : 0 < (1 - ‖q‖) ^ c := pow_pos (by linarith) c
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (lt_of_lt_of_le hpos (norm_qPochhammer_neg_pow_ge hb m c hq)) hpos).mpr
      (norm_qPochhammer_neg_pow_ge hb m c hq))
    (pow_nonneg (pow_nonneg (norm_nonneg q) a) m)

/-! ### Arm--Leg--Coarm Statistics and the 4-Region Decomposition -/

/-- Number $f(j, \ell, m; n)$ of pairs $(\lambda, v)$ with $\lambda \in \mathcal{DO}(n)$ and cell
$v \in \lambda$ having arm length `j`, leg length `l`, and coarm length (column index) `m`. -/
def oddDistinctArmLegCoarmCount (j l m n : ℕ) : ℕ :=
  ∑ p ∈ Nat.Partition.oddDistincts n,
    (((YoungDiagram.ofPartition p).armLegCells j l).filter fun c ↦ c.2 = m).card

/-- Explicit unfolding of `oddDistinctArmLegCoarmCount`. -/
theorem oddDistinctArmLegCoarmCount_def (j l m n : ℕ) :
    oddDistinctArmLegCoarmCount j l m n =
      ∑ p ∈ Nat.Partition.oddDistincts n,
        (((YoungDiagram.ofPartition p).armLegCells j l).filter fun c ↦ c.2 = m).card := rfl

/-- Formal ordinary generating series $F(j, \ell, m; X) = \sum_{n \ge 0} f(j, \ell, m; n) X^n$ in
`R⟦X⟧`. -/
noncomputable def oddDistinctArmLegCoarmSeries (R : Type*) [Semiring R] (j l m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (oddDistinctArmLegCoarmCount j l m n : R)

/-- Explicit unfolding of `oddDistinctArmLegCoarmSeries`. -/
theorem oddDistinctArmLegCoarmSeries_def (R : Type*) [Semiring R] (j l m : ℕ) :
    oddDistinctArmLegCoarmSeries R j l m =
      PowerSeries.mk fun n ↦ (oddDistinctArmLegCoarmCount j l m n : R) := rfl

@[simp, grind =]
theorem coeff_oddDistinctArmLegCoarmSeries (R : Type*) [Semiring R] (j l m n : ℕ) :
    PowerSeries.coeff n (oddDistinctArmLegCoarmSeries R j l m) =
      (oddDistinctArmLegCoarmCount j l m n : R) :=
  PowerSeries.coeff_mk n _

/-- Analytic generating function $F(j, \ell, m; q) = \sum_{n \ge 0} f(j, \ell, m; n) q^n$ on `ℂ`. -/
noncomputable def oddDistinctArmLegCoarmGenFun (j l m : ℕ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (oddDistinctArmLegCoarmCount j l m n : ℂ) * q ^ n

/-- Explicit unfolding of `oddDistinctArmLegCoarmGenFun`. -/
theorem oddDistinctArmLegCoarmGenFun_def (j l m : ℕ) (q : ℂ) :
    oddDistinctArmLegCoarmGenFun j l m q =
      ∑' n : ℕ, (oddDistinctArmLegCoarmCount j l m n : ℂ) * q ^ n := rfl

private def oddWeight (S : Finset ℕ) : ℕ := ∑ b ∈ S, (2 * b + 1)

private noncomputable def subsetSeries (R : Type*) [Semiring R] (U : Finset ℕ) : R⟦X⟧ :=
  ∑ S ∈ U.powerset, (PowerSeries.X : R⟦X⟧) ^ oddWeight S

private def oddFinsetToSC {n : ℕ} (S : Finset ℕ) (hS : oddWeight S = n) :
    {p : n.Partition // p ∈ Nat.Partition.selfConjugates n} :=
  ⟨(YoungDiagram.ofFrobeniusDiag S).toPartition
      (by rw [YoungDiagram.card_ofFrobeniusDiag]; exact hS), by
    rw [Nat.Partition.mem_selfConjugates, ← Nat.Partition.ofPartition_transpose_eq_iff,
      YoungDiagram.ofPartition_toPartition]
    exact YoungDiagram.transpose_ofFrobeniusDiag S⟩

private def oddFinsetEquivOddDistincts (n N : ℕ) (hN : n ≤ N) :
    {S : Finset ℕ // S ∈ (Finset.range N).powerset.filter fun S ↦ oddWeight S = n} ≃
      {p : n.Partition // p ∈ Nat.Partition.oddDistincts n} :=
  Equiv.trans
    { toFun := fun S ↦ oddFinsetToSC S.1 (Finset.mem_filter.mp S.2).2
      invFun := fun p ↦
        have hsc := Nat.Partition.ofPartition_transpose_eq_iff.mpr
          (Nat.Partition.mem_selfConjugates.mp p.2)
        have hwt : oddWeight (YoungDiagram.ofPartition p.1).frobArmsFinset = n := by
          rw [oddWeight, ← YoungDiagram.card_eq_sum_frobArmsFinset_of_transpose_eq hsc,
            YoungDiagram.card_ofPartition]
        ⟨(YoungDiagram.ofPartition p.1).frobArmsFinset,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun b hb ↦ by
            have hle := Finset.single_le_sum (f := fun x ↦ 2 * x + 1) (fun _ _ ↦ Nat.zero_le _) hb
            exact Finset.mem_range.mpr (by rw [oddWeight] at hwt; omega), hwt⟩⟩
      left_inv := fun S ↦ Subtype.ext <| by
        simp [oddFinsetToSC, YoungDiagram.ofPartition_toPartition,
          YoungDiagram.frobArmsFinset_ofFrobeniusDiag]
      right_inv := fun p ↦ Subtype.ext <| YoungDiagram.ofPartition_injective <| by
        have hsc := Nat.Partition.ofPartition_transpose_eq_iff.mpr
          (Nat.Partition.mem_selfConjugates.mp p.2)
        simpa [oddFinsetToSC, YoungDiagram.ofPartition_toPartition] using
          YoungDiagram.ofFrobeniusDiag_frobArmsFinset_of_transpose_eq hsc }
    (Nat.Partition.selfConjugatesEquivOddDistincts n)

private theorem oddFinsetEquivOddDistincts_apply_parts {n N : ℕ} (hN : n ≤ N)
    (S : {S : Finset ℕ // S ∈ (Finset.range N).powerset.filter fun S ↦ oddWeight S = n}) :
    (oddFinsetEquivOddDistincts n N hN S).1.parts = S.1.val.map (2 * · + 1) := by
  simp only [oddFinsetEquivOddDistincts, Equiv.trans_apply, Equiv.coe_fn_mk,
    Nat.Partition.selfConjugatesEquivOddDistincts_apply_parts, oddFinsetToSC,
    YoungDiagram.ofPartition_toPartition, YoungDiagram.frobArmsFinset_ofFrobeniusDiag]

private theorem count_map_two_mul_add_one (S : Finset ℕ) (k : ℕ) :
    (S.val.map (2 * · + 1)).count k = if Odd k ∧ k / 2 ∈ S then 1 else 0 := by
  have hnodup : (S.val.map (2 * · + 1)).Nodup := S.nodup.map fun a b h ↦ by omega
  by_cases h : Odd k ∧ k / 2 ∈ S
  · rw [ite_eq_left h]
    refine Multiset.nodup_iff_count_eq_one.mp hnodup k (Multiset.mem_map.mpr ?_)
    obtain ⟨⟨r, rfl⟩, hr⟩ := h
    exact ⟨r, by rwa [show (2 * r + 1) / 2 = r by omega] at hr, rfl⟩
  · rw [ite_eq_right h]
    refine Multiset.count_eq_zero_of_notMem fun hmem ↦ h ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hmem
    exact ⟨⟨b, rfl⟩, by rw [show (2 * b + 1) / 2 = b by omega]; exact hb⟩

private theorem sum_Icc_count_oddFinset (S : Finset ℕ) (m j : ℕ) :
    ∑ d ∈ Finset.Icc 1 j, (S.val.map (2 * · + 1)).count (m + d) =
      (S.filter fun b ↦ m < 2 * b + 1 ∧ 2 * b + 1 ≤ m + j).card := by
  simp_rw [count_map_two_mul_add_one]; rw [← Finset.card_filter]
  refine Finset.card_bij (fun d _ ↦ (m + d) / 2) ?_ ?_ ?_
  · intro d hd; rcases Finset.mem_filter.mp hd with ⟨hdI, ⟨r, hr⟩, hmem⟩
    rcases Finset.mem_Icc.mp hdI with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨hmem, by omega, by omega⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    rcases (Finset.mem_filter.mp hd₁).2.1 with ⟨r₁, hr₁⟩
    rcases (Finset.mem_filter.mp hd₂).2.1 with ⟨r₂, hr₂⟩; omega
  · intro b hb; rcases Finset.mem_filter.mp hb with ⟨hbS, hlo, hhi⟩
    exact ⟨2 * b + 1 - m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      ⟨b, by omega⟩, by rw [show (m + (2 * b + 1 - m)) / 2 = b by omega]; exact hbS⟩, by omega⟩

private theorem card_armLegCells_col_of_parts {n : ℕ} {p : n.Partition} {S : Finset ℕ}
    (hp : p.parts = S.val.map (2 * · + 1)) (j l m : ℕ) :
    (((YoungDiagram.ofPartition p).armLegCells j l).filter fun c ↦ c.2 = m).card =
      if ∃ a ∈ S, m + j = 2 * a ∧ (S.filter fun b ↦ m < 2 * b + 1 ∧ b < a).card = l
      then 1 else 0 := by
  set F := ((YoungDiagram.ofPartition p).armLegCells j l).filter fun c ↦ c.2 = m
  have hle1 : F.card ≤ 1 := Finset.card_le_one.mpr fun ⟨i₁, c₁⟩ hc₁ ⟨i₂, c₂⟩ hc₂ ↦ by
    rcases Finset.mem_filter.mp hc₁ with ⟨h1, rfl⟩
    rcases Finset.mem_filter.mp hc₂ with ⟨h2, hc2⟩
    dsimp only at hc2; subst hc2
    exact Prod.ext (YoungDiagram.eq_of_mem_armLegCells_col h1 h2) rfl
  have hiff : F.Nonempty ↔
      ∃ a ∈ S, m + j = 2 * a ∧ (S.filter fun b ↦ m < 2 * b + 1 ∧ b < a).card = l := by
    have hne_iff : F.Nonempty ↔ ∃ i, (i, m) ∈ (YoungDiagram.ofPartition p).armLegCells j l :=
      ⟨fun ⟨⟨i, _⟩, hc⟩ ↦ by rcases Finset.mem_filter.mp hc with ⟨hm, rfl⟩; exact ⟨i, hm⟩,
       fun ⟨i, hi⟩ ↦ ⟨(i, m), Finset.mem_filter.mpr ⟨hi, rfl⟩⟩⟩
    rw [hne_iff, YoungDiagram.exists_mem_armLegCells_iff]
    simp only [YoungDiagram.rowMult_ofPartition, hp]
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos j), sum_Icc_count_oddFinset,
      count_map_two_mul_add_one]
    split_ifs with hlast
    · obtain ⟨⟨a, ha_eq⟩, haS⟩ := hlast
      rw [show (m + (j + 1)) / 2 = a by omega] at haS
      have hfilt : (S.filter fun b ↦ m < 2 * b + 1 ∧ 2 * b + 1 ≤ m + j) =
          S.filter fun b ↦ m < 2 * b + 1 ∧ b < a := by
        ext b; simp only [Finset.mem_filter]; constructor <;> intro ⟨hb, h1, h2⟩ <;>
          exact ⟨hb, h1, by omega⟩
      rw [hfilt]
      exact ⟨fun hl ↦ ⟨a, haS, by omega, by omega⟩, fun ⟨a', _, hmaj', hl⟩ ↦ by
        have : a' = a := by omega
        subst this; omega⟩
    · exact ⟨fun hl ↦ by omega, fun ⟨a, haS, hmaj, _⟩ ↦
        absurd ⟨⟨a, by omega⟩, by rw [show (m + (j + 1)) / 2 = a by omega]; exact haS⟩ hlast⟩
  by_cases h : ∃ a ∈ S, m + j = 2 * a ∧ (S.filter fun b ↦ m < 2 * b + 1 ∧ b < a).card = l
  · rw [ite_eq_left h]; have := Finset.card_pos.mpr (hiff.mpr h); omega
  · rw [ite_eq_right h]
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (mt hiff.mp h))

/-- Combinatorial characterization of `oddDistinctArmLegCoarmCount j l m n` via odd-part index sets
`S ⊆ Finset.range N` (for any cutoff `n ≤ N`): a box `(i, m)` with arm `j` and leg `l` corresponds
bijectively to an index `a ∈ S` with `m + j = 2 * a` and
`(S.filter fun b ↦ m < 2 * b + 1 ∧ b < a).card = l`. -/
theorem oddDistinctArmLegCoarmCount_eq_card_finset (j l m n N : ℕ) (hN : n ≤ N) :
    oddDistinctArmLegCoarmCount j l m n =
      ((Finset.range N).powerset.filter fun S ↦
        (∑ b ∈ S, (2 * b + 1)) = n ∧
          ∃ a ∈ S, m + j = 2 * a ∧ (S.filter fun b ↦ m < 2 * b + 1 ∧ b < a).card = l).card := by
  rw [oddDistinctArmLegCoarmCount_def,
    ← Finset.sum_attach (Nat.Partition.oddDistincts n)
      (fun p ↦ (((YoungDiagram.ofPartition p).armLegCells j l).filter fun c ↦ c.2 = m).card),
    ← Finset.sum_equiv (s := ((Finset.range N).powerset.filter fun S ↦ oddWeight S = n).attach)
      (oddFinsetEquivOddDistincts n N hN) (by simp) fun _ _ ↦ rfl]
  have hterm : ∀ S ∈ ((Finset.range N).powerset.filter fun S ↦ oddWeight S = n).attach,
      (((YoungDiagram.ofPartition (oddFinsetEquivOddDistincts n N hN S).1).armLegCells j l).filter
        fun c ↦ c.2 = m).card =
      if ∃ a ∈ S.1, m + j = 2 * a ∧ (S.1.filter fun b ↦ m < 2 * b + 1 ∧ b < a).card = l
      then 1 else 0 := fun S _ ↦
    card_armLegCells_col_of_parts (oddFinsetEquivOddDistincts_apply_parts hN S) j l m
  rw [Finset.sum_congr rfl hterm, Finset.sum_attach
    ((Finset.range N).powerset.filter fun S ↦ oddWeight S = n)
    (fun S ↦ if ∃ a ∈ S, m + j = 2 * a ∧ (S.filter fun b ↦ m < 2 * b + 1 ∧ b < a).card = l
      then 1 else 0),
    ← Finset.card_filter, Finset.filter_filter]
  rfl

/-- If `m + j` is odd, no cell of a partition into distinct odd parts has arm length `j` and
coarm length `m`. -/
theorem oddDistinctArmLegCoarmCount_eq_zero_of_odd_add {j l m n : ℕ} (hodd : Odd (m + j)) :
    oddDistinctArmLegCoarmCount j l m n = 0 := by
  rw [oddDistinctArmLegCoarmCount_eq_card_finset j l m n n le_rfl, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro S hS; obtain ⟨_, _, a, _, heq, _⟩ := Finset.mem_filter.mp hS
  obtain ⟨r, hr⟩ := hodd; omega

private theorem oddDistinctArmLegCoarmCount_eq_zero_of_le {j l m n : ℕ} (h : n ≤ m) :
    oddDistinctArmLegCoarmCount j l m n = 0 := by
  rw [oddDistinctArmLegCoarmCount_def, Finset.sum_eq_zero]
  intro p _; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro c hc
  rcases Finset.mem_filter.mp hc with ⟨hmem, rfl⟩
  have hrow : c.2 < (YoungDiagram.ofPartition p).rowLen c.1 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_armLegCells.mp hmem).1
  have hrow0 : (YoungDiagram.ofPartition p).rowLen c.1 ≤ (YoungDiagram.ofPartition p).rowLen 0 :=
    (YoungDiagram.ofPartition p).rowLen_anti 0 c.1 (Nat.zero_le _)
  have hle : (YoungDiagram.ofPartition p).rowLen 0 ≤ n := by
    rw [← Nat.Partition.largestPart_eq_rowLen_zero]; exact p.largestPart_le
  omega

private theorem subsetSeries_eq_prod (R : Type*) [CommSemiring R] (U : Finset ℕ) :
    subsetSeries R U = ∏ b ∈ U, (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * b + 1)) := by
  rw [Finset.prod_one_add, subsetSeries]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [oddWeight, Finset.prod_pow_eq_pow_sum]

private theorem subsetSeries_union_of_disjoint (R : Type*) [CommSemiring R] {U V : Finset ℕ}
    (h : Disjoint U V) :
    subsetSeries R (U ∪ V) = subsetSeries R U * subsetSeries R V := by
  rw [subsetSeries_eq_prod, subsetSeries_eq_prod, subsetSeries_eq_prod, Finset.prod_union h]

private theorem subsetSeries_Ico_eq_qPochhammer (R : Type*) [CommRing R] (s len : ℕ) :
    subsetSeries R (Finset.Ico s (s + len)) =
      TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * s + 1))
        ((PowerSeries.X : R⟦X⟧) ^ 2) len := by
  rw [subsetSeries_eq_prod, TauCeti.qPochhammer_def]
  refine Finset.prod_bij (fun b _ ↦ b - s)
    (fun b hb ↦ by rw [Finset.mem_Ico] at hb; exact Finset.mem_range.mpr (by omega))
    (fun b₁ h₁ b₂ h₂ heq ↦ by rw [Finset.mem_Ico] at h₁ h₂; omega)
    (fun k hk ↦ by rw [Finset.mem_range] at hk
                   exact ⟨s + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    fun b hb ↦ by
      rw [Finset.mem_Ico] at hb
      rw [show 2 * b + 1 = (2 * s + 1) + 2 * (b - s) by omega, pow_add, pow_mul, neg_mul,
        sub_neg_eq_add]

private theorem sum_powersetCard_Ico_oddWeight (R : Type*) [CommSemiring R] (s j' l : ℕ) :
    ∑ B ∈ (Finset.Ico s (s + j')).powersetCard l, (PowerSeries.X : R⟦X⟧) ^ oddWeight B =
      (PowerSeries.X : R⟦X⟧) ^ ((2 * s + 1) * l + l * (l - 1)) *
        QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) j' l := by
  have hbij :
      ∑ B ∈ (Finset.Ico s (s + j')).powersetCard l, (PowerSeries.X : R⟦X⟧) ^ oddWeight B =
        ∑ T ∈ (Finset.range j').powersetCard l,
          (PowerSeries.X : R⟦X⟧) ^ ((2 * s + 1) * l) *
            ((PowerSeries.X : R⟦X⟧) ^ 2) ^ (∑ c ∈ T, c) := by
    refine (Finset.sum_bij (fun T _ ↦ T.image (s + ·)) ?_ ?_ ?_ ?_).symm
    · intro T hT; rcases Finset.mem_powersetCard.mp hT with ⟨hsub, hcard⟩
      refine Finset.mem_powersetCard.mpr ⟨fun b hb ↦ ?_,
        by rw [Finset.card_image_of_injective _ (add_right_injective s), hcard]⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
      have := Finset.mem_range.mp (hsub hc); exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro T₁ _ T₂ _ heq; ext c; simpa [Finset.mem_image] using Finset.ext_iff.mp heq (s + c)
    · intro B hB; rcases Finset.mem_powersetCard.mp hB with ⟨hsub, hcard⟩
      refine ⟨B.image (· - s), Finset.mem_powersetCard.mpr ⟨fun c hc ↦ ?_, ?_⟩, ?_⟩
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
        have := Finset.mem_Ico.mp (hsub hb); exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_image_of_injOn, hcard]
        intro b₁ hb₁ b₂ hb₂ heq
        have := Finset.mem_Ico.mp (hsub hb₁); have := Finset.mem_Ico.mp (hsub hb₂)
        dsimp at heq; omega
      · ext b; simp only [Finset.mem_image]
        exact ⟨fun ⟨_, ⟨b', hb', rfl⟩, h⟩ ↦ by
            have := Finset.mem_Ico.mp (hsub hb'); rwa [← h, show s + (b' - s) = b' by omega],
          fun hb ↦ ⟨b - s, ⟨b, hb, rfl⟩, by have := Finset.mem_Ico.mp (hsub hb); omega⟩⟩
    · intro T hT
      have hcard := (Finset.mem_powersetCard.mp hT).2
      rw [oddWeight, Finset.sum_image (fun _ _ _ _ h ↦ add_right_injective s h)]
      have hsum : ∑ c ∈ T, (2 * (s + c) + 1) = (2 * s + 1) * l + 2 * ∑ c ∈ T, c := by
        calc
          ∑ c ∈ T, (2 * (s + c) + 1) = ∑ c ∈ T, ((2 * s + 1) + 2 * c) :=
            Finset.sum_congr rfl fun _ _ ↦ by omega
          _ = (∑ _c ∈ T, (2 * s + 1)) + ∑ c ∈ T, 2 * c := Finset.sum_add_distrib
          _ = (2 * s + 1) * l + 2 * ∑ c ∈ T, c := by
            rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm l, ← Finset.mul_sum]
      rw [hsum, pow_add, ← pow_mul]
  rw [hbij, ← Finset.mul_sum, qBinom_powersetCard_sum, ← mul_assoc, ← pow_mul, ← pow_add,
    two_mul_choose_half]

private theorem four_region_sum_factor (R : Type*) [CommRing R] {s j' l N : ℕ}
    (hN : s + j' + 1 ≤ N) :
    ∑ S ∈ (Finset.range N).powerset.filter
        (fun S ↦ s + j' ∈ S ∧ (S.filter fun b ↦ s ≤ b ∧ b < s + j').card = l),
        (PowerSeries.X : R⟦X⟧) ^ oddWeight S =
      subsetSeries R (Finset.range s) *
        (∑ B ∈ (Finset.Ico s (s + j')).powersetCard l, (PowerSeries.X : R⟦X⟧) ^ oddWeight B) *
        (PowerSeries.X : R⟦X⟧) ^ (2 * (s + j') + 1) *
        subsetSeries R (Finset.Ico (s + j' + 1) N) := by
  set a := s + j'
  set UA := Finset.range s; set UB := Finset.Ico s a; set UC := Finset.Ico (a + 1) N
  have hprod_eq :
      subsetSeries R UA *
          (∑ B ∈ UB.powersetCard l, (PowerSeries.X : R⟦X⟧) ^ oddWeight B) *
          (PowerSeries.X : R⟦X⟧) ^ (2 * a + 1) * subsetSeries R UC =
        ∑ x ∈ (UA.powerset ×ˢ UB.powersetCard l) ×ˢ UC.powerset,
          (PowerSeries.X : R⟦X⟧) ^ oddWeight x.1.1 * (PowerSeries.X : R⟦X⟧) ^ oddWeight x.1.2 *
            (PowerSeries.X : R⟦X⟧) ^ (2 * a + 1) * (PowerSeries.X : R⟦X⟧) ^ oddWeight x.2 := by
    rw [subsetSeries, subsetSeries, Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun C _ ↦ by rw [Finset.sum_mul, Finset.sum_mul]
  rw [hprod_eq]
  refine (Finset.sum_nbij' (fun x ↦ x.1.1 ∪ x.1.2 ∪ insert a x.2)
    (fun S ↦ ((S.filter (· < s), S.filter fun b ↦ s ≤ b ∧ b < a), S.filter (a < ·)))
    ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨⟨A, B⟩, C⟩ hx
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_powersetCard,
      UA, UB, UC] at hx
    rcases hx with ⟨⟨hA, hB, hBcard⟩, hC⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun b hb ↦ ?_,
      Finset.mem_union_right _ (Finset.mem_insert_self a C), ?_⟩
    · simp only [Finset.mem_union, Finset.mem_insert] at hb
      rcases hb with (hb | hb) | rfl | hb
      · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (hA hb)) (by omega))
      · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp (hB hb)).2 (by omega))
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (Finset.mem_Ico.mp (hC hb)).2
    · have hfilt : (A ∪ B ∪ insert a C).filter (fun b ↦ s ≤ b ∧ b < a) = B := by
        ext b; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
        exact ⟨fun ⟨hb, hlo, hhi⟩ ↦ by
            rcases hb with (hb | hb) | rfl | hb
            · exact absurd (Finset.mem_range.mp (hA hb)) (by omega)
            · exact hb
            · omega
            · exact absurd (Finset.mem_Ico.mp (hC hb)).1 (by omega),
          fun hb ↦ ⟨Or.inl (Or.inr hb), Finset.mem_Ico.mp (hB hb)⟩⟩
      rw [hfilt, hBcard]
  · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSN, _, hcard⟩
    have hsub := Finset.mem_powerset.mp hSN
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_powersetCard, UA, UB, UC]
    exact ⟨⟨fun b hb ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hb).2,
      fun b hb ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hb).2, hcard⟩,
      fun b hb ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hb).2,
        Finset.mem_range.mp (hsub (Finset.mem_filter.mp hb).1)⟩⟩
  · rintro ⟨⟨A, B⟩, C⟩ hx
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_powersetCard,
      UA, UB, UC] at hx
    rcases hx with ⟨⟨hA, hB, _⟩, hC⟩
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · ext b; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
      exact ⟨fun ⟨hb, hlt⟩ ↦ by
          rcases hb with (hb | hb) | rfl | hb
          · exact hb
          · exact absurd (Finset.mem_Ico.mp (hB hb)).1 (by omega)
          · omega
          · exact absurd (Finset.mem_Ico.mp (hC hb)).1 (by omega),
        fun hb ↦ ⟨Or.inl (Or.inl hb), Finset.mem_range.mp (hA hb)⟩⟩
    · ext b; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
      exact ⟨fun ⟨hb, hlo, hhi⟩ ↦ by
          rcases hb with (hb | hb) | rfl | hb
          · exact absurd (Finset.mem_range.mp (hA hb)) (by omega)
          · exact hb
          · omega
          · exact absurd (Finset.mem_Ico.mp (hC hb)).1 (by omega),
        fun hb ↦ ⟨Or.inl (Or.inr hb), Finset.mem_Ico.mp (hB hb)⟩⟩
    · ext b; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
      exact ⟨fun ⟨hb, hgt⟩ ↦ by
          rcases hb with (hb | hb) | rfl | hb
          · exact absurd (Finset.mem_range.mp (hA hb)) (by omega)
          · exact absurd (Finset.mem_Ico.mp (hB hb)).2 (by omega)
          · omega
          · exact hb,
        fun hb ↦ ⟨Or.inr (Or.inr hb), (Finset.mem_Ico.mp (hC hb)).1⟩⟩
  · intro S hS; rcases Finset.mem_filter.mp hS with ⟨_, haS, _⟩
    ext b; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ((⟨hb, _⟩ | ⟨hb, _⟩) | rfl | ⟨hb, _⟩) <;> [exact hb; exact hb; exact haS; exact hb]
    · intro hb
      by_cases h1 : b < s
      · exact Or.inl (Or.inl ⟨hb, h1⟩)
      · by_cases h2 : b < a
        · exact Or.inl (Or.inr ⟨hb, Nat.not_lt.mp h1, h2⟩)
        · by_cases h3 : b = a
          · exact Or.inr (Or.inl h3)
          · exact Or.inr (Or.inr ⟨hb, by omega⟩)
  · rintro ⟨⟨A, B⟩, C⟩ hx
    simp only [Finset.mem_product, Finset.mem_powerset, Finset.mem_powersetCard,
      UA, UB, UC] at hx
    rcases hx with ⟨⟨hA, hB, _⟩, hC⟩
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun b hbA hbB ↦ by
      have := Finset.mem_range.mp (hA hbA); have := (Finset.mem_Ico.mp (hB hbB)).1; omega
    have hAB_aC : Disjoint (A ∪ B) (insert a C) := Finset.disjoint_left.mpr fun b hb1 hb2 ↦ by
      simp only [Finset.mem_union, Finset.mem_insert] at hb1 hb2
      rcases hb1 with hbA | hbB
      · have := Finset.mem_range.mp (hA hbA)
        rcases hb2 with rfl | hbC <;> [omega; (have := (Finset.mem_Ico.mp (hC hbC)).1; omega)]
      · have := (Finset.mem_Ico.mp (hB hbB)).2
        rcases hb2 with rfl | hbC <;> [omega; (have := (Finset.mem_Ico.mp (hC hbC)).1; omega)]
    have haC : a ∉ C := fun ha ↦ by have := (Finset.mem_Ico.mp (hC ha)).1; omega
    have hwt : oddWeight (A ∪ B ∪ insert a C) =
        oddWeight A + oddWeight B + (2 * a + 1) + oddWeight C := by
      simp only [oddWeight, Finset.sum_union hAB_aC, Finset.sum_union hAB, Finset.sum_insert haC]
      omega
    dsimp only; rw [hwt]; simp only [pow_add]

private theorem four_region_cutoff_identity (R : Type*) [CommRing R] {s j' l N : ℕ}
    (hN : s + j' + 1 ≤ N) :
    TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * s + 1)) ((PowerSeries.X : R⟦X⟧) ^ 2)
        (j' + 1) *
      (∑ S ∈ (Finset.range N).powerset.filter
          (fun S ↦ s + j' ∈ S ∧ (S.filter fun b ↦ s ≤ b ∧ b < s + j').card = l),
        (PowerSeries.X : R⟦X⟧) ^ oddWeight S) =
      (PowerSeries.X : R⟦X⟧) ^ ((2 * s + 1) * (l + 1) + 2 * j' + l * (l - 1)) *
        QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) j' l *
        subsetSeries R (Finset.range N) := by
  set a := s + j'
  have hpart : subsetSeries R (Finset.range s) * subsetSeries R (Finset.Ico s (a + 1)) *
      subsetSeries R (Finset.Ico (a + 1) N) = subsetSeries R (Finset.range N) := by
    have hdisj1 : Disjoint (Finset.range s) (Finset.Ico s (a + 1)) :=
      Finset.disjoint_left.mpr fun b h1 h2 ↦ by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    have hdisj2 : Disjoint (Finset.range s ∪ Finset.Ico s (a + 1)) (Finset.Ico (a + 1) N) :=
      Finset.disjoint_left.mpr fun b h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [← subsetSeries_union_of_disjoint R hdisj1, ← subsetSeries_union_of_disjoint R hdisj2]
    congr 1; ext b; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hpoch :
      TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * s + 1))
          ((PowerSeries.X : R⟦X⟧) ^ 2) (j' + 1) =
        subsetSeries R (Finset.Ico s (a + 1)) := by
    rw [← subsetSeries_Ico_eq_qPochhammer R s (j' + 1), show s + (j' + 1) = a + 1 by omega]
  rw [four_region_sum_factor R hN, hpoch, sum_powersetCard_Ico_oddWeight R s j' l]
  calc
    subsetSeries R (Finset.Ico s (a + 1)) *
        (subsetSeries R (Finset.range s) *
          ((PowerSeries.X : R⟦X⟧) ^ ((2 * s + 1) * l + l * (l - 1)) *
            QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) j' l) *
          (PowerSeries.X : R⟦X⟧) ^ (2 * a + 1) * subsetSeries R (Finset.Ico (a + 1) N))
      = ((PowerSeries.X : R⟦X⟧) ^ ((2 * s + 1) * l + l * (l - 1)) *
          (PowerSeries.X : R⟦X⟧) ^ (2 * a + 1)) *
          QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) j' l *
          (subsetSeries R (Finset.range s) * subsetSeries R (Finset.Ico s (a + 1)) *
            subsetSeries R (Finset.Ico (a + 1) N)) := by ring
    _ = (PowerSeries.X : R⟦X⟧) ^ ((2 * s + 1) * (l + 1) + 2 * j' + l * (l - 1)) *
          QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) j' l *
          subsetSeries R (Finset.range N) := by
          rw [hpart, ← pow_add]; congr 2; congr 1; dsimp [a]; ring

private theorem coeff_eq_of_coeff_le {R : Type*} [Semiring R] {n : ℕ} {f g : R⟦X⟧}
    (h : ∀ d ≤ n, PowerSeries.coeff d f = PowerSeries.coeff d g) (p : R⟦X⟧) :
    PowerSeries.coeff n (p * f) = PowerSeries.coeff n (p * g) := by
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have := Finset.mem_antidiagonal.mp hx
  rw [h x.2 (by omega)]

private theorem coeff_subsetSeries_eq_oddDistinctsSeries (R : Type*) [Semiring R] {n N : ℕ}
    (hN : n ≤ N) :
    ∀ d ≤ n, PowerSeries.coeff d (subsetSeries R (Finset.range N)) =
      PowerSeries.coeff d (Nat.Partition.oddDistinctsSeries R) := by
  intro d hd
  rw [Nat.Partition.coeff_oddDistinctsSeries, subsetSeries, map_sum]
  have hcoeff : ∀ S ∈ (Finset.range N).powerset,
      PowerSeries.coeff d ((PowerSeries.X : R⟦X⟧) ^ oddWeight S) =
        if oddWeight S = d then (1 : R) else 0 := fun S _ ↦ by
    rw [PowerSeries.coeff_X_pow]
    by_cases h : oddWeight S = d
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (fun heq ↦ h heq.symm), ite_eq_right h]
  rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1; rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (oddFinsetEquivOddDistincts d N (hd.trans hN))

private theorem coeff_four_region_cutoff_eq (R : Type*) [Semiring R] {j l m s j' n N : ℕ}
    (hmj : m + j = 2 * (s + j'))
    (hb : ∀ b : ℕ, (m < 2 * b + 1 ∧ b < s + j') ↔ (s ≤ b ∧ b < s + j'))
    (hN : n ≤ N) :
    ∀ d ≤ n,
      PowerSeries.coeff d
          (∑ S ∈ (Finset.range N).powerset.filter
              (fun S ↦ s + j' ∈ S ∧ (S.filter fun b ↦ s ≤ b ∧ b < s + j').card = l),
            (PowerSeries.X : R⟦X⟧) ^ oddWeight S) =
        PowerSeries.coeff d (oddDistinctArmLegCoarmSeries R j l m) := by
  intro d hd
  rw [coeff_oddDistinctArmLegCoarmSeries,
    oddDistinctArmLegCoarmCount_eq_card_finset j l m d N (hd.trans hN), map_sum]
  have hcoeff : ∀ S ∈ (Finset.range N).powerset.filter
      (fun S ↦ s + j' ∈ S ∧ (S.filter fun b ↦ s ≤ b ∧ b < s + j').card = l),
      PowerSeries.coeff d ((PowerSeries.X : R⟦X⟧) ^ oddWeight S) =
        if oddWeight S = d then (1 : R) else 0 := fun S _ ↦ by
    rw [PowerSeries.coeff_X_pow]
    by_cases h : oddWeight S = d
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (fun heq ↦ h heq.symm), ite_eq_right h]
  rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
  congr 2; ext S; simp only [Finset.mem_filter]
  have hfilt : (S.filter fun b ↦ m < 2 * b + 1 ∧ b < s + j') =
      S.filter fun b ↦ s ≤ b ∧ b < s + j' := by ext b; simp only [Finset.mem_filter, hb b]
  exact ⟨fun ⟨hSN, ⟨haS, hcard⟩, hwt⟩ ↦ ⟨hSN, hwt, s + j', haS, hmj, by rwa [hfilt]⟩,
    fun ⟨hSN, hwt, a, haS, heq, hcard⟩ ↦ by
      have ha : a = s + j' := by omega
      subst ha; exact ⟨hSN, ⟨haS, by rwa [← hfilt]⟩, hwt⟩⟩

/-- Denominator-cleared formal power series 4-region identity for even coarm `2 * m'` and even
arm `2 * j'` over any commutative ring `R`. -/
theorem qPochhammer_mul_oddDistinctArmLegCoarmSeries_even (R : Type*) [CommRing R]
    (j' l m' : ℕ) :
    TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * m' + 1))
        ((PowerSeries.X : R⟦X⟧) ^ 2) (j' + 1) *
      oddDistinctArmLegCoarmSeries R (2 * j') l (2 * m') =
      (PowerSeries.X : R⟦X⟧) ^ ((2 * m' + 1) * (l + 1) + 2 * j' + l * (l - 1)) *
        QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) j' l *
        Nat.Partition.oddDistinctsSeries R := by
  ext n; let N := max n (m' + j' + 1)
  have hcut := four_region_cutoff_identity R (s := m') (j' := j') (l := l) (N := N)
    (le_max_right _ _)
  have hL := coeff_eq_of_coeff_le
    (coeff_four_region_cutoff_eq R (j := 2 * j') (l := l) (m := 2 * m') (s := m') (j' := j')
      (by omega) (fun b ↦ by omega) (le_max_left n (m' + j' + 1)))
    (TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * m' + 1))
      ((PowerSeries.X : R⟦X⟧) ^ 2) (j' + 1))
  have hR := coeff_eq_of_coeff_le
    (coeff_subsetSeries_eq_oddDistinctsSeries R (le_max_left n (m' + j' + 1)))
    ((PowerSeries.X : R⟦X⟧) ^ ((2 * m' + 1) * (l + 1) + 2 * j' + l * (l - 1)) *
      QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) j' l)
  rw [← hL, hcut, hR]

/-- Denominator-cleared formal power series 4-region identity for odd coarm `2 * m' + 1` and odd
arm `2 * j' + 1` over any commutative ring `R`. -/
theorem qPochhammer_mul_oddDistinctArmLegCoarmSeries_odd (R : Type*) [CommRing R]
    (j' l m' : ℕ) :
    TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * m' + 3))
        ((PowerSeries.X : R⟦X⟧) ^ 2) (j' + 1) *
      oddDistinctArmLegCoarmSeries R (2 * j' + 1) l (2 * m' + 1) =
      (PowerSeries.X : R⟦X⟧) ^ ((2 * m' + 2) * (l + 1) + 2 * j' + 1 + l ^ 2) *
        QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) j' l *
        Nat.Partition.oddDistinctsSeries R := by
  ext n; let N := max n (m' + 1 + j' + 1)
  have hcut := four_region_cutoff_identity R (s := m' + 1) (j' := j') (l := l) (N := N)
    (le_max_right _ _)
  have hexp :
      (2 * (m' + 1) + 1) * (l + 1) + 2 * j' + l * (l - 1) =
        (2 * m' + 2) * (l + 1) + 2 * j' + 1 + l ^ 2 := by
    have hl : l + l * (l - 1) = l ^ 2 := by
      cases l with | zero => simp | succ r => simp only [Nat.add_sub_cancel, sq]; ring
    have : (2 * (m' + 1) + 1) * (l + 1) = (2 * m' + 2) * (l + 1) + l + 1 := by ring
    omega
  rw [hexp, show 2 * (m' + 1) + 1 = 2 * m' + 3 by omega] at hcut
  have hL := coeff_eq_of_coeff_le
    (coeff_four_region_cutoff_eq R (j := 2 * j' + 1) (l := l) (m := 2 * m' + 1) (s := m' + 1)
      (j' := j') (by omega) (fun b ↦ by omega) (le_max_left n (m' + 1 + j' + 1)))
    (TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * m' + 3))
      ((PowerSeries.X : R⟦X⟧) ^ 2) (j' + 1))
  have hR := coeff_eq_of_coeff_le
    (coeff_subsetSeries_eq_oddDistinctsSeries R (le_max_left n (m' + 1 + j' + 1)))
    ((PowerSeries.X : R⟦X⟧) ^ ((2 * m' + 2) * (l + 1) + 2 * j' + 1 + l ^ 2) *
      QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) j' l)
  rw [← hL, hcut, hR]

/-! ### Analytic 4-Region Generating-Function Identities on the Unit Disk -/

private theorem oddDistinctArmLegCoarmCount_le_hookCount (j l m n : ℕ) :
    oddDistinctArmLegCoarmCount j l m n ≤ oddDistinctHookCount (j + l + 1) n := by
  rw [oddDistinctArmLegCoarmCount_def, oddDistinctHookCount_def]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Nat.Partition.hookCount_def, YoungDiagram.hookCount_def]
  refine Finset.card_le_card fun c hc ↦ ?_
  rcases YoungDiagram.mem_armLegCells.mp (Finset.mem_filter.mp hc).1 with ⟨hcell, harm, hleg⟩
  exact YoungDiagram.mem_hookCells.mpr ⟨hcell, by rw [YoungDiagram.hookLength_def, harm, hleg]⟩

/-- For `‖q‖ < 1`, the generating series `∑ n, f(j, l, m; n) * q ^ n` is summable. -/
theorem summable_oddDistinctArmLegCoarmCount_mul_pow (j l m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (oddDistinctArmLegCoarmCount j l m n : ℂ) * q ^ n := by
  refine Summable.of_norm_bounded (summable_oddDistinctHookCount_mul_pow (j + l + 1) hq).norm
    fun n ↦ ?_
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (oddDistinctArmLegCoarmCount_le_hookCount j l m n))
    (pow_nonneg (norm_nonneg q) n)

private theorem hasSum_coeff_X_pow_mul {f : ℂ⟦X⟧} {q S : ℂ}
    (hf : HasSum (fun n : ℕ ↦ PowerSeries.coeff n f * q ^ n) S) (k : ℕ) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n ((PowerSeries.X : ℂ⟦X⟧) ^ k * f) * q ^ n)
      (q ^ k * S) := by
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k,
      PowerSeries.coeff i ((PowerSeries.X : ℂ⟦X⟧) ^ k * f) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)),
        zero_mul]
  rw [hzero, sub_zero]
  refine (hf.mul_left (q ^ k)).congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left k n), Nat.add_sub_cancel, pow_add]
  ring

private theorem hasSum_coeff_poly_mul {p : Polynomial ℂ} {f : ℂ⟦X⟧} {q S : ℂ}
    (hf : HasSum (fun n : ℕ ↦ PowerSeries.coeff n f * q ^ n) S) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n ((p : ℂ⟦X⟧) * f) * q ^ n) (p.eval q * S) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.eval_add, add_mul]
    exact (ih₁.add ih₂).congr_fun fun n ↦ by rw [Polynomial.coe_add, add_mul, map_add, add_mul]
  | monomial k c =>
    have h := (hasSum_coeff_X_pow_mul hf k).mul_left c
    rw [Polynomial.eval_monomial]
    have hmon : (Polynomial.monomial k c : ℂ⟦X⟧) =
        PowerSeries.C c * (PowerSeries.X : ℂ⟦X⟧) ^ k := by
      ext n
      rw [Polynomial.coeff_coe, Polynomial.coeff_monomial, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [Ne.symm hkn]
    convert h using 1
    · ext n; rw [hmon, mul_assoc, PowerSeries.coeff_C_mul]; ring
    · ring

private theorem oddDistinctArmLegCoarmGenFun_of_series {j l m b c E j' k : ℕ}
    (hb : 1 ≤ b) {q : ℂ} (hq : ‖q‖ < 1)
    (hser :
      TauCeti.qPochhammer (-(PowerSeries.X : ℂ⟦X⟧) ^ (2 * k + b))
          ((PowerSeries.X : ℂ⟦X⟧) ^ 2) c *
        oddDistinctArmLegCoarmSeries ℂ j l m =
        (PowerSeries.X : ℂ⟦X⟧) ^ E * QAnalogue.qBinom ((PowerSeries.X : ℂ⟦X⟧) ^ 2) j' l *
          Nat.Partition.oddDistinctsSeries ℂ) :
    oddDistinctArmLegCoarmGenFun j l m q =
      q ^ E * QAnalogue.qBinom (q ^ 2) j' l *
        (xi q / TauCeti.qPochhammer (-q ^ (2 * k + b)) (q ^ 2) c) := by
  have hF : HasSum (fun n : ℕ ↦ PowerSeries.coeff n (oddDistinctArmLegCoarmSeries ℂ j l m) * q ^ n)
      (oddDistinctArmLegCoarmGenFun j l m q) := by
    simpa only [coeff_oddDistinctArmLegCoarmSeries, oddDistinctArmLegCoarmGenFun_def] using
      (summable_oddDistinctArmLegCoarmCount_mul_pow j l m hq).hasSum
  have hD : HasSum (fun n : ℕ ↦ PowerSeries.coeff n (Nat.Partition.oddDistinctsSeries ℂ) * q ^ n)
      (xi q) := by
    simpa only [Nat.Partition.coeff_oddDistinctsSeries] using hasSum_oddDistincts_card_eq_xi hq
  let P : Polynomial ℂ :=
    TauCeti.qPochhammer (-(Polynomial.X : Polynomial ℂ) ^ (2 * k + b))
      ((Polynomial.X : Polynomial ℂ) ^ 2) c
  let Q : Polynomial ℂ :=
    (Polynomial.X : Polynomial ℂ) ^ E * QAnalogue.qBinom ((Polynomial.X : Polynomial ℂ) ^ 2) j' l
  have hPcoe : (P : ℂ⟦X⟧) =
      TauCeti.qPochhammer (-(PowerSeries.X : ℂ⟦X⟧) ^ (2 * k + b))
        ((PowerSeries.X : ℂ⟦X⟧) ^ 2) c := by
    change (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) P = _
    simp [P, TauCeti.map_qPochhammer]
  have hQcoe : (Q : ℂ⟦X⟧) =
      (PowerSeries.X : ℂ⟦X⟧) ^ E * QAnalogue.qBinom ((PowerSeries.X : ℂ⟦X⟧) ^ 2) j' l := by
    change (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) Q = _
    dsimp only [Q]; rw [map_mul, map_pow, QAnalogue.map_qBinom]; simp
  have hPeval : P.eval q = TauCeti.qPochhammer (-q ^ (2 * k + b)) (q ^ 2) c := by
    change (Polynomial.evalRingHom q) P = _; simp [P, TauCeti.map_qPochhammer]
  have hQeval : Q.eval q = q ^ E * QAnalogue.qBinom (q ^ 2) j' l := by
    change (Polynomial.evalRingHom q) Q = _
    dsimp only [Q]; rw [map_mul, map_pow, QAnalogue.map_qBinom]; simp
  have hL := hasSum_coeff_poly_mul (p := P) hF
  have hR := hasSum_coeff_poly_mul (p := Q) hD
  rw [hPcoe, hser, ← hQcoe] at hL
  have heq := hL.unique hR
  rw [hPeval, hQeval] at heq
  rw [mul_div_assoc', eq_div_iff (qPochhammer_neg_pow_ne_zero hb k c hq)]
  linear_combination heq

/-- Analytic 4-region generating-function identity for even coarm `2 * m'` and even arm `2 * j'`
on the open unit disk `‖q‖ < 1`. -/
theorem oddDistinctArmLegCoarmGenFun_even (j' l m' : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    oddDistinctArmLegCoarmGenFun (2 * j') l (2 * m') q =
      q ^ ((2 * m' + 1) * (l + 1) + 2 * j' + l * (l - 1)) * QAnalogue.qBinom (q ^ 2) j' l *
        (xi q / TauCeti.qPochhammer (-q ^ (2 * m' + 1)) (q ^ 2) (j' + 1)) :=
  oddDistinctArmLegCoarmGenFun_of_series (b := 1) le_rfl hq
    (qPochhammer_mul_oddDistinctArmLegCoarmSeries_even ℂ j' l m')

/-- Analytic 4-region generating-function identity for odd coarm `2 * m' + 1` and odd arm
`2 * j' + 1` on the open unit disk `‖q‖ < 1`. -/
theorem oddDistinctArmLegCoarmGenFun_odd (j' l m' : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    oddDistinctArmLegCoarmGenFun (2 * j' + 1) l (2 * m' + 1) q =
      q ^ ((2 * m' + 2) * (l + 1) + 2 * j' + 1 + l ^ 2) * QAnalogue.qBinom (q ^ 2) j' l *
        (xi q / TauCeti.qPochhammer (-q ^ (2 * m' + 3)) (q ^ 2) (j' + 1)) :=
  oddDistinctArmLegCoarmGenFun_of_series (b := 3) (by omega) hq
    (qPochhammer_mul_oddDistinctArmLegCoarmSeries_odd ℂ j' l m')

/-! ### Reindexing Infrastructure for Even and Odd Hook Lengths -/

private def armLegTotalCount (j l n : ℕ) : ℕ :=
  ∑ p ∈ Nat.Partition.oddDistincts n, ((YoungDiagram.ofPartition p).armLegCells j l).card

private theorem oddDistinctHookCount_eq_sum_armLegTotalCount (t n : ℕ) :
    oddDistinctHookCount t n = ∑ j ∈ Finset.range t, armLegTotalCount j (t - 1 - j) n := by
  rw [oddDistinctHookCount_def]
  simp_rw [Nat.Partition.hookCount_def, YoungDiagram.hookCount_eq_sum_card_armLegCells]
  rw [Finset.sum_comm]; rfl

private theorem armLegTotalCount_eq_sum_range (j l n : ℕ) :
    armLegTotalCount j l n = ∑ m ∈ Finset.range n, oddDistinctArmLegCoarmCount j l m n := by
  rw [armLegTotalCount]; simp_rw [oddDistinctArmLegCoarmCount_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.card_eq_sum_card_fiberwise fun c hc ↦ ?_
  have hrow : c.2 < (YoungDiagram.ofPartition p).rowLen c.1 :=
    YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_armLegCells.mp hc).1
  have hrow0 : (YoungDiagram.ofPartition p).rowLen c.1 ≤ (YoungDiagram.ofPartition p).rowLen 0 :=
    (YoungDiagram.ofPartition p).rowLen_anti 0 c.1 (Nat.zero_le _)
  have hle : (YoungDiagram.ofPartition p).rowLen 0 ≤ n := by
    rw [← Nat.Partition.largestPart_eq_rowLen_zero]; exact p.largestPart_le
  exact Finset.mem_range.mpr (lt_of_lt_of_le (lt_of_lt_of_le hrow hrow0) hle)

private theorem sum_range_two_mul_split (f : ℕ → ℕ) (k : ℕ) :
    ∑ m ∈ Finset.range (2 * k), f m =
      (∑ m' ∈ Finset.range k, f (2 * m')) + ∑ m' ∈ Finset.range k, f (2 * m' + 1) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring

private theorem armLegTotalCount_even_eq_sum_range (j' l n : ℕ) :
    armLegTotalCount (2 * j') l n =
      ∑ m' ∈ Finset.range (n + 1), oddDistinctArmLegCoarmCount (2 * j') l (2 * m') n := by
  rw [armLegTotalCount_eq_sum_range]
  have hext :
      ∑ m ∈ Finset.range n, oddDistinctArmLegCoarmCount (2 * j') l m n =
        ∑ m ∈ Finset.range (2 * (n + 1)), oddDistinctArmLegCoarmCount (2 * j') l m n :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦
      oddDistinctArmLegCoarmCount_eq_zero_of_le (by rw [Finset.mem_range] at hm; omega)
  rw [hext, sum_range_two_mul_split]
  have hzero :
      ∑ m' ∈ Finset.range (n + 1), oddDistinctArmLegCoarmCount (2 * j') l (2 * m' + 1) n = 0 :=
    Finset.sum_eq_zero fun m' _ ↦
      oddDistinctArmLegCoarmCount_eq_zero_of_odd_add ⟨m' + j', by omega⟩
  rw [hzero, add_zero]

private theorem armLegTotalCount_odd_eq_sum_range (j' l n : ℕ) :
    armLegTotalCount (2 * j' + 1) l n =
      ∑ m' ∈ Finset.range (n + 1), oddDistinctArmLegCoarmCount (2 * j' + 1) l (2 * m' + 1) n := by
  rw [armLegTotalCount_eq_sum_range]
  have hext :
      ∑ m ∈ Finset.range n, oddDistinctArmLegCoarmCount (2 * j' + 1) l m n =
        ∑ m ∈ Finset.range (2 * (n + 1)), oddDistinctArmLegCoarmCount (2 * j' + 1) l m n :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦
      oddDistinctArmLegCoarmCount_eq_zero_of_le (by rw [Finset.mem_range] at hm; omega)
  rw [hext, sum_range_two_mul_split]
  have hzero :
      ∑ m' ∈ Finset.range (n + 1), oddDistinctArmLegCoarmCount (2 * j' + 1) l (2 * m') n = 0 :=
    Finset.sum_eq_zero fun m' _ ↦
      oddDistinctArmLegCoarmCount_eq_zero_of_odd_add ⟨m' + j', by omega⟩
  rw [hzero, zero_add]

private theorem sum_filter_drop_lt {M : Type*} [AddCommMonoid M] (t : ℕ) (P : ℕ → Prop)
    [DecidablePred P] (g : ℕ → ℕ → M) (hg0 : ∀ j' l, j' < l → g j' l = 0) :
    ∑ j ∈ (Finset.range t).filter P, g (j / 2) (t - 1 - j) =
      ∑ j ∈ (Finset.range t).filter (fun j ↦ P j ∧ t - 1 - j ≤ j / 2),
        g (j / 2) (t - 1 - j) := by
  refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hnot ↦ ?_).symm
  · rcases Finset.mem_filter.mp hj with ⟨hjr, hP, _⟩; exact Finset.mem_filter.mpr ⟨hjr, hP⟩
  · rcases Finset.mem_filter.mp hj with ⟨hjr, hP⟩
    have hlt : j / 2 < t - 1 - j := by
      by_contra hge; exact hnot (Finset.mem_filter.mpr ⟨hjr, hP, Nat.not_lt.mp hge⟩)
    exact hg0 _ _ hlt

private theorem sum_range_reindex_even {M : Type*} [AddCommMonoid M] {t : ℕ} (ht : 2 ≤ t)
    (heven : Even t) (gEven gOdd : ℕ → ℕ → M) (hEven0 : ∀ j' l, j' < l → gEven j' l = 0)
    (hOdd0 : ∀ j' l, j' < l → gOdd j' l = 0) :
    ∑ j ∈ Finset.range t, (if Even j then gEven (j / 2) (t - 1 - j) else gOdd (j / 2) (t - 1 - j)) =
      (∑ k ∈ Finset.range ((t + 2) / 6), gEven ((t - 2 * k - 2) / 2) (2 * k + 1)) +
      ∑ k ∈ Finset.range ((t + 4) / 6), gOdd ((t - 2 * k - 2) / 2) (2 * k) := by
  classical
  obtain ⟨r, rfl⟩ := heven; have hr : 1 ≤ r := by omega
  rw [Finset.sum_ite]; congr 1
  · rw [sum_filter_drop_lt (r + r) Even gEven hEven0]
    refine (Finset.sum_nbij' (fun k ↦ r + r - 2 * k - 2) (fun j ↦ (r + r - 1 - j) / 2)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro k hk; have := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨r - k - 1, by omega⟩, by omega⟩
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjr, ⟨j', rfl⟩, hle⟩
      have := Finset.mem_range.mp hjr; exact Finset.mem_range.mpr (by omega)
    · intro k hk; have := Finset.mem_range.mp hk; omega
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjr, ⟨j', rfl⟩, hle⟩
      have := Finset.mem_range.mp hjr; omega
    · intro k hk; have := Finset.mem_range.mp hk; congr 1; omega
  · rw [sum_filter_drop_lt (r + r) (fun j ↦ ¬ Even j) gOdd hOdd0]
    refine (Finset.sum_nbij' (fun k ↦ r + r - 2 * k - 1) (fun j ↦ (r + r - 1 - j) / 2)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro k hk; have := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        Nat.not_even_iff_odd.mpr ⟨r - k - 1, by omega⟩, by omega⟩
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjr, hnev, hle⟩
      obtain ⟨j', rfl⟩ := Nat.not_even_iff_odd.mp hnev
      have := Finset.mem_range.mp hjr; exact Finset.mem_range.mpr (by omega)
    · intro k hk; have := Finset.mem_range.mp hk; omega
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjr, hnev, hle⟩
      obtain ⟨j', rfl⟩ := Nat.not_even_iff_odd.mp hnev
      have := Finset.mem_range.mp hjr; omega
    · intro k hk; have := Finset.mem_range.mp hk; congr 1 <;> omega

private theorem sum_range_reindex_odd {M : Type*} [AddCommMonoid M] {t : ℕ} (hodd : Odd t)
    (gEven gOdd : ℕ → ℕ → M) (hEven0 : ∀ j' l, j' < l → gEven j' l = 0)
    (hOdd0 : ∀ j' l, j' < l → gOdd j' l = 0) :
    ∑ j ∈ Finset.range t, (if Even j then gEven (j / 2) (t - 1 - j) else gOdd (j / 2) (t - 1 - j)) =
      (∑ k ∈ Finset.range ((t + 5) / 6), gEven ((t - 2 * k - 1) / 2) (2 * k)) +
      ∑ k ∈ Finset.range ((t + 1) / 6), gOdd ((t - 2 * k - 3) / 2) (2 * k + 1) := by
  classical
  obtain ⟨r, rfl⟩ := hodd; rw [Finset.sum_ite]; congr 1
  · rw [sum_filter_drop_lt (2 * r + 1) Even gEven hEven0]
    refine (Finset.sum_nbij' (fun k ↦ 2 * r + 1 - 2 * k - 1) (fun j ↦ (2 * r + 1 - 1 - j) / 2)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro k hk; have := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨r - k, by omega⟩, by omega⟩
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjr, ⟨j', rfl⟩, hle⟩
      have := Finset.mem_range.mp hjr; exact Finset.mem_range.mpr (by omega)
    · intro k hk; have := Finset.mem_range.mp hk; omega
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjr, ⟨j', rfl⟩, hle⟩
      have := Finset.mem_range.mp hjr; omega
    · intro k hk; have := Finset.mem_range.mp hk; congr 1; omega
  · rw [sum_filter_drop_lt (2 * r + 1) (fun j ↦ ¬ Even j) gOdd hOdd0]
    refine (Finset.sum_nbij' (fun k ↦ 2 * r + 1 - 2 * k - 2) (fun j ↦ (2 * r + 1 - 1 - j) / 2)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro k hk; have := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        Nat.not_even_iff_odd.mpr ⟨r - k - 1, by omega⟩, by omega⟩
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjr, hnev, hle⟩
      obtain ⟨j', rfl⟩ := Nat.not_even_iff_odd.mp hnev
      have := Finset.mem_range.mp hjr; exact Finset.mem_range.mpr (by omega)
    · intro k hk; have := Finset.mem_range.mp hk; omega
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hjr, hnev, hle⟩
      obtain ⟨j', rfl⟩ := Nat.not_even_iff_odd.mp hnev
      have := Finset.mem_range.mp hjr; omega
    · intro k hk; have := Finset.mem_range.mp hk; congr 1 <;> omega

private theorem exp_even_sum1_eq {r k : ℕ} (hk : k < (r + r + 2) / 6) :
    (2 * k + 1 + 1) + 2 * ((r + r - 2 * k - 2) / 2) + (2 * k + 1) * (2 * k + 1 - 1) =
      r + r + 4 * k ^ 2 + 2 * k := by
  have hdiv : 2 * ((r + r - 2 * k - 2) / 2) = r + r - 2 * k - 2 := by omega
  rw [hdiv, show 2 * k + 1 - 1 = 2 * k by omega]
  have : (2 * k + 1) * (2 * k) = 4 * k ^ 2 + 2 * k := by ring
  omega

private theorem exp_even_sum2_eq {r k : ℕ} (hk : k < (r + r + 4) / 6) :
    2 * (2 * k + 1) + 2 * ((r + r - 2 * k - 2) / 2) + 1 + (2 * k) ^ 2 =
      r + r + 4 * k ^ 2 + 2 * k + 1 := by
  have hdiv : 2 * ((r + r - 2 * k - 2) / 2) = r + r - 2 * k - 2 := by omega
  have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
  omega

private theorem exp_odd_sum1_eq {r k : ℕ} (hk : k < (2 * r + 1 + 5) / 6) :
    (2 * k + 1) + 2 * ((2 * r + 1 - 2 * k - 1) / 2) + 2 * k * (2 * k - 1) =
      2 * r + 1 + 4 * k ^ 2 - 2 * k := by
  have hdiv : 2 * ((2 * r + 1 - 2 * k - 1) / 2) = 2 * r + 1 - 2 * k - 1 := by omega
  rw [hdiv]
  cases k with
  | zero => simp; omega
  | succ m =>
    have hmul : 2 * (m + 1) * (2 * (m + 1) - 1) = 4 * (m + 1) ^ 2 - 2 * (m + 1) := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
      have : 4 * (m + 1) ^ 2 = 2 * (m + 1) * (2 * m + 1) + 2 * (m + 1) := by ring
      omega
    have hge : 2 * (m + 1) ≤ 4 * (m + 1) ^ 2 := by nlinarith
    rw [hmul]; omega

private theorem exp_odd_sum2_eq {r k : ℕ} (hk : k < (2 * r + 1 + 1) / 6) :
    2 * (2 * k + 1 + 1) + 2 * ((2 * r + 1 - 2 * k - 3) / 2) + 1 + (2 * k + 1) ^ 2 =
      2 * r + 1 + 4 * k ^ 2 + 6 * k + 3 := by
  have hdiv : 2 * ((2 * r + 1 - 2 * k - 3) / 2) = 2 * r + 1 - 2 * k - 3 := by omega
  have : (2 * k + 1) ^ 2 = 4 * k ^ 2 + 4 * k + 1 := by ring
  omega

/-! ### Generic Assembly for Analytic and Formal Repaired Generating Functions -/

private theorem assemble_hook_even {R : Type*} [CommRing R] {t : ℕ} (ht : 2 ≤ t) (heven : Even t)
    (X ξ : R) (F : ℕ → ℕ → ℕ → R) :
    ∑ j ∈ Finset.range t,
      (if Even j then
        ξ * (X ^ ((t - 1 - j + 1) + 2 * (j / 2) + (t - 1 - j) * (t - 1 - j - 1)) *
          QAnalogue.qBinom (X ^ 2) (j / 2) (t - 1 - j) *
          F (2 * (t - 1 - j + 1)) 1 (j / 2 + 1))
      else
        ξ * (X ^ (2 * (t - 1 - j + 1) + 2 * (j / 2) + 1 + (t - 1 - j) ^ 2) *
          QAnalogue.qBinom (X ^ 2) (j / 2) (t - 1 - j) *
          F (2 * (t - 1 - j + 1)) 3 (j / 2 + 1))) =
      ξ *
        ((∑ k ∈ Finset.range ((t + 2) / 6),
            X ^ (t + 4 * k ^ 2 + 2 * k) *
              QAnalogue.qBinom (X ^ 2) ((t - 2 * k - 2) / 2) (2 * k + 1) *
              F (2 * (2 * k + 2)) 1 ((t - 2 * k) / 2)) +
         ∑ k ∈ Finset.range ((t + 4) / 6),
           X ^ (t + 4 * k ^ 2 + 2 * k + 1) *
             QAnalogue.qBinom (X ^ 2) ((t - 2 * k - 2) / 2) (2 * k) *
             F (2 * (2 * k + 1)) 3 ((t - 2 * k) / 2)) := by
  rw [sum_range_reindex_even ht heven
    (fun j' l ↦ ξ * (X ^ ((l + 1) + 2 * j' + l * (l - 1)) * QAnalogue.qBinom (X ^ 2) j' l *
      F (2 * (l + 1)) 1 (j' + 1)))
    (fun j' l ↦ ξ * (X ^ (2 * (l + 1) + 2 * j' + 1 + l ^ 2) * QAnalogue.qBinom (X ^ 2) j' l *
      F (2 * (l + 1)) 3 (j' + 1)))
    (fun j' l hlt ↦ by rw [QAnalogue.qBinom_eq_zero_of_lt _ hlt, mul_zero, zero_mul, mul_zero])
    (fun j' l hlt ↦ by rw [QAnalogue.qBinom_eq_zero_of_lt _ hlt, mul_zero, zero_mul, mul_zero])]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  obtain ⟨r, rfl⟩ := heven; congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [exp_even_sum1_eq hk', show (r + r - 2 * k - 2) / 2 + 1 = (r + r - 2 * k) / 2 by omega]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [exp_even_sum2_eq hk', show (r + r - 2 * k - 2) / 2 + 1 = (r + r - 2 * k) / 2 by omega]

private theorem assemble_hook_odd {R : Type*} [CommRing R] {t : ℕ} (hodd : Odd t)
    (X ξ : R) (F : ℕ → ℕ → ℕ → R) :
    ∑ j ∈ Finset.range t,
      (if Even j then
        ξ * (X ^ ((t - 1 - j + 1) + 2 * (j / 2) + (t - 1 - j) * (t - 1 - j - 1)) *
          QAnalogue.qBinom (X ^ 2) (j / 2) (t - 1 - j) *
          F (2 * (t - 1 - j + 1)) 1 (j / 2 + 1))
      else
        ξ * (X ^ (2 * (t - 1 - j + 1) + 2 * (j / 2) + 1 + (t - 1 - j) ^ 2) *
          QAnalogue.qBinom (X ^ 2) (j / 2) (t - 1 - j) *
          F (2 * (t - 1 - j + 1)) 3 (j / 2 + 1))) =
      ξ *
        ((∑ k ∈ Finset.range ((t + 5) / 6),
            X ^ (t + 4 * k ^ 2 - 2 * k) *
              QAnalogue.qBinom (X ^ 2) ((t - 2 * k - 1) / 2) (2 * k) *
              F (2 * (2 * k + 1)) 1 ((t - 2 * k + 1) / 2)) +
         ∑ k ∈ Finset.range ((t + 1) / 6),
           X ^ (t + 4 * k ^ 2 + 6 * k + 3) *
             QAnalogue.qBinom (X ^ 2) ((t - 2 * k - 3) / 2) (2 * k + 1) *
             F (2 * (2 * k + 2)) 3 ((t - 2 * k - 1) / 2)) := by
  rw [sum_range_reindex_odd hodd
    (fun j' l ↦ ξ * (X ^ ((l + 1) + 2 * j' + l * (l - 1)) * QAnalogue.qBinom (X ^ 2) j' l *
      F (2 * (l + 1)) 1 (j' + 1)))
    (fun j' l ↦ ξ * (X ^ (2 * (l + 1) + 2 * j' + 1 + l ^ 2) * QAnalogue.qBinom (X ^ 2) j' l *
      F (2 * (l + 1)) 3 (j' + 1)))
    (fun j' l hlt ↦ by rw [QAnalogue.qBinom_eq_zero_of_lt _ hlt, mul_zero, zero_mul, mul_zero])
    (fun j' l hlt ↦ by rw [QAnalogue.qBinom_eq_zero_of_lt _ hlt, mul_zero, zero_mul, mul_zero])]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  obtain ⟨r, rfl⟩ := hodd; congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [exp_odd_sum1_eq hk',
      show (2 * r + 1 - 2 * k - 1) / 2 + 1 = (2 * r + 1 - 2 * k + 1) / 2 by omega]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    rw [exp_odd_sum2_eq hk',
      show (2 * r + 1 - 2 * k - 3) / 2 + 1 = (2 * r + 1 - 2 * k - 1) / 2 by omega]

/-! ### Repaired Analytic Generating Functions for $B_t^*(q)$ and $L_t(q)$ -/

private theorem armLegTotalCount_le_hookCount (j l n : ℕ) :
    armLegTotalCount j l n ≤ oddDistinctHookCount (j + l + 1) n := by
  rw [armLegTotalCount, oddDistinctHookCount_def]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [Nat.Partition.hookCount_def, YoungDiagram.hookCount_def]
  refine Finset.card_le_card fun c hc ↦ ?_
  rcases YoungDiagram.mem_armLegCells.mp hc with ⟨hcell, harm, hleg⟩
  exact YoungDiagram.mem_hookCells.mpr ⟨hcell, by rw [YoungDiagram.hookLength_def, harm, hleg]⟩

private theorem summable_armLegTotalCount_mul_pow (j l : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (armLegTotalCount j l n : ℂ) * q ^ n := by
  refine Summable.of_norm_bounded (summable_oddDistinctHookCount_mul_pow (j + l + 1) hq).norm
    fun n ↦ ?_
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (armLegTotalCount_le_hookCount j l n))
    (pow_nonneg (norm_nonneg q) n)

private theorem tsum_armLegTotalCount_eq_tsum_coarm {j l p : ℕ}
    (hsum : ∀ n, armLegTotalCount j l n =
      ∑ m' ∈ Finset.range (n + 1), oddDistinctArmLegCoarmCount j l (2 * m' + p) n)
    {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (armLegTotalCount j l n : ℂ) * q ^ n =
      ∑' m' : ℕ, oddDistinctArmLegCoarmGenFun j l (2 * m' + p) q := by
  let f : ℕ → ℕ → ℂ := fun n m' ↦
    (oddDistinctArmLegCoarmCount j l (2 * m' + p) n : ℂ) * q ^ n
  have hrow_zero : ∀ n m', m' ∉ Finset.range (n + 1) → f n m' = 0 := fun n m' hm ↦ by
    have hge : n ≤ 2 * m' + p := by rw [Finset.mem_range] at hm; omega
    simp [f, oddDistinctArmLegCoarmCount_eq_zero_of_le hge]
  have hrow_sum : ∀ n, ∑' m' : ℕ, f n m' = (armLegTotalCount j l n : ℂ) * q ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) (hrow_zero n), hsum n, Nat.cast_sum, Finset.sum_mul]
  have hnorm_row : ∀ n,
      ∑' m' : ℕ, ‖f n m'‖ = (armLegTotalCount j l n : ℝ) * ‖q‖ ^ n := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun m' hm ↦ by rw [hrow_zero n m' hm, norm_zero],
      hsum n, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m' _ ↦ by simp [f, norm_pow]
  have hprod_norm : Summable fun x : ℕ × ℕ ↦ ‖Function.uncurry f x‖ := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun n ↦ summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun m' hm ↦ by
      rw [Function.uncurry_apply_pair, hrow_zero n m' hm, norm_zero], ?_⟩
    simp_rw [Function.uncurry_apply_pair, hnorm_row]
    simpa only [norm_mul, norm_pow, Complex.norm_natCast] using
      (summable_armLegTotalCount_mul_pow j l hq).norm
  calc
    ∑' n : ℕ, (armLegTotalCount j l n : ℂ) * q ^ n = ∑' n : ℕ, ∑' m' : ℕ, f n m' :=
      tsum_congr fun n ↦ (hrow_sum n).symm
    _ = ∑' m' : ℕ, ∑' n : ℕ, f n m' := (Summable.of_norm hprod_norm).tsum_comm.symm
    _ = ∑' m' : ℕ, oddDistinctArmLegCoarmGenFun j l (2 * m' + p) q := rfl

private theorem oddDistinctHookGenFun_eq_sum_armLeg (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    oddDistinctHookGenFun t q =
      ∑ j ∈ Finset.range t,
        if Even j then
          xi q * (q ^ ((t - 1 - j + 1) + 2 * (j / 2) + (t - 1 - j) * (t - 1 - j - 1)) *
            QAnalogue.qBinom (q ^ 2) (j / 2) (t - 1 - j) *
            Fabc (2 * (t - 1 - j + 1)) 1 (j / 2 + 1) q)
        else
          xi q * (q ^ (2 * (t - 1 - j + 1) + 2 * (j / 2) + 1 + (t - 1 - j) ^ 2) *
            QAnalogue.qBinom (q ^ 2) (j / 2) (t - 1 - j) *
            Fabc (2 * (t - 1 - j + 1)) 3 (j / 2 + 1) q) := by
  rw [oddDistinctHookGenFun_def]
  have hcast : ∀ n : ℕ, (oddDistinctHookCount t n : ℂ) * q ^ n =
      ∑ j ∈ Finset.range t, (armLegTotalCount j (t - 1 - j) n : ℂ) * q ^ n := fun n ↦ by
    rw [oddDistinctHookCount_eq_sum_armLegTotalCount, Nat.cast_sum, Finset.sum_mul]
  simp_rw [hcast]
  rw [Summable.tsum_finsetSum fun j _ ↦ summable_armLegTotalCount_mul_pow j (t - 1 - j) hq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : Even j
  · rw [ite_eq_left hj]; obtain ⟨j', rfl⟩ := hj
    rw [show j' + j' = 2 * j' by omega, show 2 * j' / 2 = j' by omega,
      tsum_armLegTotalCount_eq_tsum_coarm (p := 0) (fun n ↦ by
        simpa using armLegTotalCount_even_eq_sum_range j' (t - 1 - 2 * j') n) hq]
    simp_rw [add_zero, oddDistinctArmLegCoarmGenFun_even j' (t - 1 - 2 * j') _ hq, Fabc_def,
      ← tsum_mul_left]
    refine tsum_congr fun m' ↦ ?_
    rw [show (2 * m' + 1) * (t - 1 - 2 * j' + 1) + 2 * j' + (t - 1 - 2 * j') * (t - 1 - 2 * j' - 1)
      = ((t - 1 - 2 * j' + 1) + 2 * j' + (t - 1 - 2 * j') * (t - 1 - 2 * j' - 1)) +
        2 * (t - 1 - 2 * j' + 1) * m' by ring, pow_add]; ring
  · rw [ite_eq_right hj]; obtain ⟨j', rfl⟩ := Nat.not_even_iff_odd.mp hj
    rw [show (2 * j' + 1) / 2 = j' by omega,
      tsum_armLegTotalCount_eq_tsum_coarm (p := 1)
        (fun n ↦ armLegTotalCount_odd_eq_sum_range j' (t - 1 - (2 * j' + 1)) n) hq]
    simp_rw [oddDistinctArmLegCoarmGenFun_odd j' (t - 1 - (2 * j' + 1)) _ hq, Fabc_def,
      ← tsum_mul_left]
    refine tsum_congr fun m' ↦ ?_
    rw [show (2 * m' + 2) * (t - 1 - (2 * j' + 1) + 1) + 2 * j' + 1 + (t - 1 - (2 * j' + 1)) ^ 2 =
      (2 * (t - 1 - (2 * j' + 1) + 1) + 2 * j' + 1 + (t - 1 - (2 * j' + 1)) ^ 2) +
        2 * (t - 1 - (2 * j' + 1) + 1) * m' by ring, pow_add]; ring

/-- **Repaired generating-function formula for $B_t^*(q)$ when `t ≥ 2` is even** on the open unit
disk `‖q‖ < 1`. -/
theorem oddDistinctHookGenFun_eq_even {t : ℕ} (ht : 2 ≤ t) (heven : Even t) {q : ℂ}
    (hq : ‖q‖ < 1) :
    oddDistinctHookGenFun t q =
      xi q *
        ((∑ k ∈ Finset.range ((t + 2) / 6),
            q ^ (t + 4 * k ^ 2 + 2 * k) *
              QAnalogue.qBinom (q ^ 2) ((t - 2 * k - 2) / 2) (2 * k + 1) *
              Fabc (2 * (2 * k + 2)) 1 ((t - 2 * k) / 2) q) +
         ∑ k ∈ Finset.range ((t + 4) / 6),
           q ^ (t + 4 * k ^ 2 + 2 * k + 1) *
             QAnalogue.qBinom (q ^ 2) ((t - 2 * k - 2) / 2) (2 * k) *
             Fabc (2 * (2 * k + 1)) 3 ((t - 2 * k) / 2) q) :=
  (oddDistinctHookGenFun_eq_sum_armLeg t hq).trans
    (assemble_hook_even ht heven q (xi q) (fun a b c ↦ Fabc a b c q))

/-- **Repaired generating-function formula for $B_t^*(q)$ when `t` is odd** on the open unit disk
`‖q‖ < 1`. -/
theorem oddDistinctHookGenFun_eq_odd {t : ℕ} (hodd : Odd t) {q : ℂ} (hq : ‖q‖ < 1) :
    oddDistinctHookGenFun t q =
      xi q *
        ((∑ k ∈ Finset.range ((t + 5) / 6),
            q ^ (t + 4 * k ^ 2 - 2 * k) *
              QAnalogue.qBinom (q ^ 2) ((t - 2 * k - 1) / 2) (2 * k) *
              Fabc (2 * (2 * k + 1)) 1 ((t - 2 * k + 1) / 2) q) +
         ∑ k ∈ Finset.range ((t + 1) / 6),
           q ^ (t + 4 * k ^ 2 + 6 * k + 3) *
             QAnalogue.qBinom (q ^ 2) ((t - 2 * k - 3) / 2) (2 * k + 1) *
             Fabc (2 * (2 * k + 2)) 3 ((t - 2 * k - 1) / 2) q) :=
  (oddDistinctHookGenFun_eq_sum_armLeg t hq).trans
    (assemble_hook_odd hodd q (xi q) (fun a b c ↦ Fabc a b c q))

/-- **Repaired formula for the normalized ratio $L_t(q) = B_t^*(q) / \xi(q)$ when `t ≥ 2` is even**
on the open unit disk `‖q‖ < 1`. -/
theorem oddDistinctHookRatio_eq_even {t : ℕ} (ht : 2 ≤ t) (heven : Even t) {q : ℂ}
    (hq : ‖q‖ < 1) :
    oddDistinctHookRatio t q =
      (∑ k ∈ Finset.range ((t + 2) / 6),
          q ^ (t + 4 * k ^ 2 + 2 * k) *
            QAnalogue.qBinom (q ^ 2) ((t - 2 * k - 2) / 2) (2 * k + 1) *
            Fabc (2 * (2 * k + 2)) 1 ((t - 2 * k) / 2) q) +
       ∑ k ∈ Finset.range ((t + 4) / 6),
         q ^ (t + 4 * k ^ 2 + 2 * k + 1) *
           QAnalogue.qBinom (q ^ 2) ((t - 2 * k - 2) / 2) (2 * k) *
           Fabc (2 * (2 * k + 1)) 3 ((t - 2 * k) / 2) q := by
  rw [oddDistinctHookRatio_def, oddDistinctHookGenFun_eq_even ht heven hq,
    mul_div_cancel_left₀ _ (xi_ne_zero hq)]

/-- **Repaired formula for the normalized ratio $L_t(q) = B_t^*(q) / \xi(q)$ when `t` is odd** on
the open unit disk `‖q‖ < 1`. -/
theorem oddDistinctHookRatio_eq_odd {t : ℕ} (hodd : Odd t) {q : ℂ} (hq : ‖q‖ < 1) :
    oddDistinctHookRatio t q =
      (∑ k ∈ Finset.range ((t + 5) / 6),
          q ^ (t + 4 * k ^ 2 - 2 * k) *
            QAnalogue.qBinom (q ^ 2) ((t - 2 * k - 1) / 2) (2 * k) *
            Fabc (2 * (2 * k + 1)) 1 ((t - 2 * k + 1) / 2) q) +
       ∑ k ∈ Finset.range ((t + 1) / 6),
         q ^ (t + 4 * k ^ 2 + 6 * k + 3) *
           QAnalogue.qBinom (q ^ 2) ((t - 2 * k - 3) / 2) (2 * k + 1) *
           Fabc (2 * (2 * k + 2)) 3 ((t - 2 * k - 1) / 2) q := by
  rw [oddDistinctHookRatio_def, oddDistinctHookGenFun_eq_odd hodd hq,
    mul_div_cancel_left₀ _ (xi_ne_zero hq)]

/-! ### Repaired Formal Power Series Formulas for $B_t^*(X)$ -/

/-- Formal power series counterpart of $F_{a,b,c}$ over a topological field `R` in
`PowerSeries.WithPiTopology`:
$\sum_{m \ge 0} X^{a m} ((-X^{2m + b}; X^2)_c)^{-1} \in R\llbracket X \rrbracket$. -/
noncomputable def FabcSeries (R : Type*) [Field R] [TopologicalSpace R] (a b c : ℕ) : R⟦X⟧ :=
  ∑' m : ℕ, (PowerSeries.X : R⟦X⟧) ^ (a * m) *
    (TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * m + b))
      ((PowerSeries.X : R⟦X⟧) ^ 2) c)⁻¹

/-- Explicit unfolding of `FabcSeries`. -/
theorem FabcSeries_def (R : Type*) [Field R] [TopologicalSpace R] (a b c : ℕ) :
    FabcSeries R a b c =
      ∑' m : ℕ, (PowerSeries.X : R⟦X⟧) ^ (a * m) *
        (TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * m + b))
          ((PowerSeries.X : R⟦X⟧) ^ 2) c)⁻¹ := rfl

private theorem constantCoeff_qPochhammer_neg_X_pow {R : Type*} [CommRing R]
    {b : ℕ} (hb : 1 ≤ b) (m c : ℕ) :
    PowerSeries.constantCoeff
      (TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * m + b))
        ((PowerSeries.X : R⟦X⟧) ^ 2) c) = 1 := by
  rw [TauCeti.qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun k _ ↦ by simp [zero_pow (by omega : 2 * m + b ≠ 0)]

private theorem coeff_tsum_of_coeff_eq_zero {R : Type*} [Semiring R] [TopologicalSpace R]
    [T2Space R] {f : ℕ → R⟦X⟧} (hf : ∀ d m, d < m → PowerSeries.coeff d (f m) = 0) (d : ℕ) :
    PowerSeries.coeff d (∑' m : ℕ, f m) =
      ∑ m ∈ Finset.range (d + 1), PowerSeries.coeff d (f m) := by
  let g : R⟦X⟧ := PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (f m)
  have hsum : HasSum f g := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro n; rw [PowerSeries.coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦ hf n m (by rw [Finset.mem_range] at hm; omega)
  rw [hsum.tsum_eq, PowerSeries.coeff_mk]

private theorem mul_tsum_of_coeff_eq_zero {R : Type*} [Semiring R] [TopologicalSpace R]
    [T2Space R] (A : R⟦X⟧) {f : ℕ → R⟦X⟧}
    (hf : ∀ d m, d < m → PowerSeries.coeff d (f m) = 0) :
    A * ∑' m : ℕ, f m = ∑' m : ℕ, A * f m := by
  have hAf : ∀ d m, d < m → PowerSeries.coeff d (A * f m) = 0 := fun d m hdm ↦ by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have := Finset.mem_antidiagonal.mp hx; rw [hf x.2 m (by omega), mul_zero]
  ext d; rw [PowerSeries.coeff_mul, coeff_tsum_of_coeff_eq_zero hAf]
  have hstep : ∀ x ∈ Finset.antidiagonal d,
      PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 (∑' m : ℕ, f m) =
        ∑ m ∈ Finset.range (d + 1), PowerSeries.coeff x.1 A * PowerSeries.coeff x.2 (f m) := by
    intro x hx
    have hx2 : x.2 ≤ d := by have := Finset.mem_antidiagonal.mp hx; omega
    rw [coeff_tsum_of_coeff_eq_zero hf, Finset.mul_sum]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
    rw [hf x.2 m (by rw [Finset.mem_range] at hm; omega), mul_zero]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ (PowerSeries.coeff_mul d A (f m)).symm

private theorem coeff_X_pow_mul_eq_zero_of_lt {R : Type*} [Semiring R] {a : ℕ} (ha : 1 ≤ a)
    (g : ℕ → R⟦X⟧) :
    ∀ d m, d < m → PowerSeries.coeff d ((PowerSeries.X : R⟦X⟧) ^ (a * m) * g m) = 0 := by
  intro d m hdm
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right]
  have : m ≤ a * m := Nat.le_mul_of_pos_left m ha; omega

private noncomputable def armLegSeries (R : Type*) [Semiring R] (j l : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (armLegTotalCount j l n : R)

private theorem armLegSeries_eq_of_rel (R : Type*) [Field R] [TopologicalSpace R] [T2Space R]
    {j l p b j' E₀ : ℕ} (hb : 1 ≤ b)
    (hsum : ∀ n, armLegTotalCount j l n =
      ∑ m ∈ Finset.range (n + 1), oddDistinctArmLegCoarmCount j l (2 * m + p) n)
    (hrel : ∀ m,
      TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * m + b))
          ((PowerSeries.X : R⟦X⟧) ^ 2) (j' + 1) *
        oddDistinctArmLegCoarmSeries R j l (2 * m + p) =
      (PowerSeries.X : R⟦X⟧) ^ (E₀ + 2 * (l + 1) * m) *
        QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) j' l *
        Nat.Partition.oddDistinctsSeries R) :
    armLegSeries R j l =
      Nat.Partition.oddDistinctsSeries R *
        ((PowerSeries.X : R⟦X⟧) ^ E₀ * QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) j' l *
          FabcSeries R (2 * (l + 1)) b (j' + 1)) := by
  have hvanL : ∀ d m, d < m →
      PowerSeries.coeff d (oddDistinctArmLegCoarmSeries R j l (2 * m + p)) = 0 := fun d m h ↦ by
    rw [coeff_oddDistinctArmLegCoarmSeries, oddDistinctArmLegCoarmCount_eq_zero_of_le (by omega),
      Nat.cast_zero]
  have hsumL : armLegSeries R j l = ∑' m : ℕ, oddDistinctArmLegCoarmSeries R j l (2 * m + p) := by
    ext d; rw [armLegSeries, PowerSeries.coeff_mk, coeff_tsum_of_coeff_eq_zero hvanL, hsum,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun m _ ↦ (coeff_oddDistinctArmLegCoarmSeries R _ _ _ _).symm
  rw [hsumL, FabcSeries_def, ← mul_assoc,
    mul_tsum_of_coeff_eq_zero _ (coeff_X_pow_mul_eq_zero_of_lt (a := 2 * (l + 1)) (by omega) _)]
  refine tsum_congr fun m ↦ ?_
  have hcc : PowerSeries.constantCoeff
      (TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * m + b))
        ((PowerSeries.X : R⟦X⟧) ^ 2) (j' + 1)) ≠ 0 := by
    rw [constantCoeff_qPochhammer_neg_X_pow hb]; exact one_ne_zero
  have hinv : oddDistinctArmLegCoarmSeries R j l (2 * m + p) =
      ((PowerSeries.X : R⟦X⟧) ^ (E₀ + 2 * (l + 1) * m) *
        QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) j' l *
        Nat.Partition.oddDistinctsSeries R) *
      (TauCeti.qPochhammer (-(PowerSeries.X : R⟦X⟧) ^ (2 * m + b))
        ((PowerSeries.X : R⟦X⟧) ^ 2) (j' + 1))⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hcc, mul_comm]; exact hrel m
  rw [hinv, pow_add]; ring

private theorem oddDistinctHookSeries_eq_sum_armLeg (R : Type*) [Field R] [TopologicalSpace R]
    [T2Space R] (t : ℕ) :
    oddDistinctHookSeries R t =
      ∑ j ∈ Finset.range t,
        if Even j then
          Nat.Partition.oddDistinctsSeries R *
            ((PowerSeries.X : R⟦X⟧) ^
                ((t - 1 - j + 1) + 2 * (j / 2) + (t - 1 - j) * (t - 1 - j - 1)) *
              QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) (j / 2) (t - 1 - j) *
              FabcSeries R (2 * (t - 1 - j + 1)) 1 (j / 2 + 1))
        else
          Nat.Partition.oddDistinctsSeries R *
            ((PowerSeries.X : R⟦X⟧) ^
                (2 * (t - 1 - j + 1) + 2 * (j / 2) + 1 + (t - 1 - j) ^ 2) *
              QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) (j / 2) (t - 1 - j) *
              FabcSeries R (2 * (t - 1 - j + 1)) 3 (j / 2 + 1)) := by
  have hsum : oddDistinctHookSeries R t = ∑ j ∈ Finset.range t, armLegSeries R j (t - 1 - j) := by
    ext n; rw [coeff_oddDistinctHookSeries, oddDistinctHookCount_eq_sum_armLegTotalCount, map_sum,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [armLegSeries, PowerSeries.coeff_mk]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : Even j
  · rw [ite_eq_left hj]; obtain ⟨j', rfl⟩ := hj
    rw [show j' + j' = 2 * j' by omega, show 2 * j' / 2 = j' by omega]
    refine armLegSeries_eq_of_rel R (p := 0) (b := 1) le_rfl
      (fun n ↦ by simpa using armLegTotalCount_even_eq_sum_range j' (t - 1 - 2 * j') n)
      fun m ↦ ?_
    have hexp : (t - 1 - 2 * j' + 1) + 2 * j' + (t - 1 - 2 * j') * (t - 1 - 2 * j' - 1) +
        2 * (t - 1 - 2 * j' + 1) * m =
        (2 * m + 1) * (t - 1 - 2 * j' + 1) + 2 * j' + (t - 1 - 2 * j') * (t - 1 - 2 * j' - 1) := by
      ring
    simpa only [add_zero, hexp] using
      qPochhammer_mul_oddDistinctArmLegCoarmSeries_even R j' (t - 1 - 2 * j') m
  · rw [ite_eq_right hj]; obtain ⟨j', rfl⟩ := Nat.not_even_iff_odd.mp hj
    rw [show (2 * j' + 1) / 2 = j' by omega]
    refine armLegSeries_eq_of_rel R (p := 1) (b := 3) (by omega)
      (fun n ↦ armLegTotalCount_odd_eq_sum_range j' (t - 1 - (2 * j' + 1)) n) fun m ↦ ?_
    simpa only [show 2 * (t - 1 - (2 * j' + 1) + 1) + 2 * j' + 1 + (t - 1 - (2 * j' + 1)) ^ 2 +
      2 * (t - 1 - (2 * j' + 1) + 1) * m =
      (2 * m + 2) * (t - 1 - (2 * j' + 1) + 1) + 2 * j' + 1 + (t - 1 - (2 * j' + 1)) ^ 2 by ring]
      using qPochhammer_mul_oddDistinctArmLegCoarmSeries_odd R j' (t - 1 - (2 * j' + 1)) m

/-- **Repaired formal power series formula for $B_t^*(X)$ when `t ≥ 2` is even**, over any
Hausdorff topological field `R` in `PowerSeries.WithPiTopology`. -/
theorem oddDistinctHookSeries_eq_even (R : Type*) [Field R] [TopologicalSpace R] [T2Space R]
    {t : ℕ} (ht : 2 ≤ t) (heven : Even t) :
    oddDistinctHookSeries R t =
      Nat.Partition.oddDistinctsSeries R *
        ((∑ k ∈ Finset.range ((t + 2) / 6),
            (PowerSeries.X : R⟦X⟧) ^ (t + 4 * k ^ 2 + 2 * k) *
              QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) ((t - 2 * k - 2) / 2) (2 * k + 1) *
              FabcSeries R (2 * (2 * k + 2)) 1 ((t - 2 * k) / 2)) +
         ∑ k ∈ Finset.range ((t + 4) / 6),
           (PowerSeries.X : R⟦X⟧) ^ (t + 4 * k ^ 2 + 2 * k + 1) *
             QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) ((t - 2 * k - 2) / 2) (2 * k) *
             FabcSeries R (2 * (2 * k + 1)) 3 ((t - 2 * k) / 2)) :=
  (oddDistinctHookSeries_eq_sum_armLeg R t).trans
    (assemble_hook_even ht heven (PowerSeries.X : R⟦X⟧) (Nat.Partition.oddDistinctsSeries R)
      (FabcSeries R))

/-- **Repaired formal power series formula for $B_t^*(X)$ when `t` is odd**, over any Hausdorff
topological field `R` in `PowerSeries.WithPiTopology`. -/
theorem oddDistinctHookSeries_eq_odd (R : Type*) [Field R] [TopologicalSpace R] [T2Space R]
    {t : ℕ} (hodd : Odd t) :
    oddDistinctHookSeries R t =
      Nat.Partition.oddDistinctsSeries R *
        ((∑ k ∈ Finset.range ((t + 5) / 6),
            (PowerSeries.X : R⟦X⟧) ^ (t + 4 * k ^ 2 - 2 * k) *
              QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) ((t - 2 * k - 1) / 2) (2 * k) *
              FabcSeries R (2 * (2 * k + 1)) 1 ((t - 2 * k + 1) / 2)) +
         ∑ k ∈ Finset.range ((t + 1) / 6),
           (PowerSeries.X : R⟦X⟧) ^ (t + 4 * k ^ 2 + 6 * k + 3) *
             QAnalogue.qBinom ((PowerSeries.X : R⟦X⟧) ^ 2) ((t - 2 * k - 3) / 2) (2 * k + 1) *
             FabcSeries R (2 * (2 * k + 2)) 3 ((t - 2 * k - 1) / 2)) :=
  (oddDistinctHookSeries_eq_sum_armLeg R t).trans
    (assemble_hook_odd hodd (PowerSeries.X : R⟦X⟧) (Nat.Partition.oddDistinctsSeries R)
      (FabcSeries R))

end Papers.arxiv_2406_18480

end
