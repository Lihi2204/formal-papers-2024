module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Kai Leung, Christian Táfula,
   "Multiplicative recurrence of Möbius transformations", arXiv:2409.12936,
   https://arxiv.org/abs/2409.12936. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12936.Basic
public import Papers.arxiv_2409_12936.ChromaticBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.NormNum

/-!
# Clique Number Criterion and Recurrence of Möbius Ratio Sets

This module formalizes Section 3 of *Multiplicative recurrence of Möbius transformations*
(`arXiv:2409.12936`), establishing infinite cliques in Möbius ratio graphs, the sufficiency
direction `(iii) ⇒ (i)`, and the full equivalence characterization of multiplicative recurrence
for Möbius ratio sets, in Lean under standard Lean axioms.

## Main declarations

* `isMultRecurrent_of_ecliqueNum_eq_top`: every subset `R ⊆ ℚ_{>0} \ {1}` whose ratio graph has
  extended clique number `⊤` is a set of measurable multiplicative recurrence (in any universe `u`).
* `mobius_reduction`: reduction of the coprime case `gcd(a, b - d) = 1` with `d < b` and
  `a ∣ b * d` to the special family `A = B * (B - 1)`, `b' = B`, `d' = B - 1`, together with the
  explicit affine parameterizations needed for simultaneous Diophantine approximation.
* `exists_isNClique_interval_of_eq_mul_pred` and `ecliqueNum_mobiusGraph_eq_top_of_eq_mul_pred`:
  every interval `{n + 1, ..., n + H_k}` contains a `k`-clique in `mobiusGraph a b a (b - 1)` when
  `a = b * (b - 1)`, and hence `ecliqueNum = ⊤`.
* `ecliqueNum_mobiusGraph_eq_top_of_dvd_lcm`: if `b ≠ d` and `a ∣ lcm(b, d)`, then
  `(mobiusGraph a b a d).ecliqueNum = ⊤`.
* `isMultRecurrent_mobiusSet_of_eq_of_dvd_lcm`, `mobiusSet_recurrent_tfae`, and
  `mobiusSet_6_3_6_2_isMultRecurrent`: the implication `(iii) ⇒ (i)`, full equivalence
  characterization, and the example `R_{6,3,6,2}`.

## Source correspondence

* Section 3 (`ultimate.tex`): `\label{lem:moreira}`, and `\label{thm:suff}`.
* Section 1 (`ultimate.tex`, Introduction): `\label{thm:main}` and the example `R_{6,3,6,2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_12936

open MeasureTheory
open scoped Nat

/-! ### Infinite clique number implies measurable multiplicative recurrence -/

private lemma indicator_sum_le_one_add_offDiag {X : Type*} (s : Finset ℕ+)
    (A : ℕ+ → Set X) (ω : X) :
    ∑ i ∈ s, (A i).indicator (1 : X → ℝ) ω ≤
      1 + ∑ p ∈ s.offDiag, (A p.1 ∩ A p.2).indicator (1 : X → ℝ) ω := by
  classical
  let t : Finset ℕ+ := s.filter (fun i ↦ ω ∈ A i)
  have hsum1 : ∑ i ∈ s, (A i).indicator (1 : X → ℝ) ω = (t.card : ℝ) := by
    simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
    rfl
  have hfilter : s.offDiag.filter (fun p ↦ ω ∈ A p.1 ∩ A p.2) = t.offDiag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag, Set.mem_inter_iff, t]
    tauto
  have hsum2 :
      ∑ p ∈ s.offDiag, (A p.1 ∩ A p.2).indicator (1 : X → ℝ) ω = (t.offDiag.card : ℝ) := by
    simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole, hfilter]
  rw [hsum1, hsum2]
  have hcard : t.card ≤ 1 + t.offDiag.card := by
    rw [Finset.offDiag_card]
    rcases Nat.lt_trichotomy t.card 1 with h0 | h1 | h2
    · have : t.card = 0 := by omega
      simp [this]
    · simp [h1]
    · have hm : t.card * t.card - t.card = t.card * (t.card - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      have hge : t.card ≤ t.card * (t.card - 1) := by
        exact Nat.le_mul_of_pos_right t.card (by omega)
      omega
  exact_mod_cast hcard

/-- If `R ⊆ ℚ_{>0} \ {1}` and `(ratioGraph R).ecliqueNum = ⊤`, then `R` is a set of
measurable multiplicative recurrence (in any universe `u`). -/
theorem isMultRecurrent_of_ecliqueNum_eq_top.{u} {R : Set ℚ}
    (hR : R ⊆ {r : ℚ | 0 < r ∧ r ≠ 1}) (hω : (ratioGraph R).ecliqueNum = ⊤) :
    IsMultRecurrent.{u} R := by
  rw [isMultRecurrent_iff]
  refine ⟨hR, fun {X} _ μ _ T _ hTmp B hB hBpos ↦ ?_⟩
  have hB_ne_top : μ B ≠ ⊤ := measure_ne_top μ B
  have hB_real_pos : 0 < μ.real B := ENNReal.toReal_pos hBpos.ne' hB_ne_top
  let k : ℕ := Nat.floor (μ.real B)⁻¹ + 1
  have hk_gt : (μ.real B)⁻¹ < (k : ℝ) := by
    dsimp only [k]
    push_cast
    exact Nat.lt_floor_add_one (μ.real B)⁻¹
  have hk_mul : 1 < (k : ℝ) * μ.real B := by
    calc (1 : ℝ) = (μ.real B)⁻¹ * μ.real B := (inv_mul_cancel₀ hB_real_pos.ne').symm
      _ < (k : ℝ) * μ.real B := mul_lt_mul_of_pos_right hk_gt hB_real_pos
  obtain ⟨s, hs⟩ := (ecliqueNum_eq_top_iff_forall_exists_isNClique (ratioGraph R)).mp hω k
  let A : ℕ+ → Set X := fun n ↦ T n ⁻¹' B
  have hA_meas : ∀ n : ℕ+, MeasurableSet (A n) := fun n ↦ hB.preimage (hTmp n).measurable
  have hA_real : ∀ n : ℕ+, μ.real (A n) = μ.real B := fun n ↦ by
    simp only [Measure.real_def, A]
    rw [(hTmp n).measure_preimage hB.nullMeasurableSet]
  have hint_ind : ∀ E : Set X, MeasurableSet E → Integrable (E.indicator (1 : X → ℝ)) μ :=
    fun E hE ↦ (integrable_const (1 : ℝ)).indicator hE
  have hint_val : ∀ E : Set X, MeasurableSet E →
      ∫ ω, E.indicator (1 : X → ℝ) ω ∂μ = μ.real E := fun E hE ↦
    integral_indicator_one hE
  have hint_lhs : Integrable (fun ω ↦ ∑ i ∈ s, (A i).indicator (1 : X → ℝ) ω) μ :=
    integrable_finsetSum s fun i _ ↦ hint_ind (A i) (hA_meas i)
  have hint_off :
      Integrable (fun ω ↦ ∑ p ∈ s.offDiag, (A p.1 ∩ A p.2).indicator (1 : X → ℝ) ω) μ :=
    integrable_finsetSum s.offDiag fun p _ ↦
      hint_ind (A p.1 ∩ A p.2) ((hA_meas p.1).inter (hA_meas p.2))
  have hint_rhs :
      Integrable (fun ω ↦ 1 + ∑ p ∈ s.offDiag, (A p.1 ∩ A p.2).indicator (1 : X → ℝ) ω) μ :=
    (integrable_const (1 : ℝ)).add hint_off
  have hmono := integral_mono hint_lhs hint_rhs (indicator_sum_le_one_add_offDiag s A)
  have hlhs_eq :
      ∫ ω, (∑ i ∈ s, (A i).indicator (1 : X → ℝ) ω) ∂μ = (k : ℝ) * μ.real B := by
    rw [integral_finsetSum s fun i _ ↦ hint_ind (A i) (hA_meas i)]
    calc ∑ i ∈ s, ∫ ω, (A i).indicator (1 : X → ℝ) ω ∂μ
        = ∑ i ∈ s, μ.real (A i) :=
          Finset.sum_congr rfl fun i _ ↦ hint_val (A i) (hA_meas i)
      _ = ∑ _ ∈ s, μ.real B := Finset.sum_congr rfl fun i _ ↦ hA_real i
      _ = (s.card : ℝ) * μ.real B := by simp [nsmul_eq_mul]
      _ = (k : ℝ) * μ.real B := by rw [hs.card_eq]
  have hrhs_eq :
      ∫ ω, (1 + ∑ p ∈ s.offDiag, (A p.1 ∩ A p.2).indicator (1 : X → ℝ) ω) ∂μ =
        1 + ∑ p ∈ s.offDiag, μ.real (A p.1 ∩ A p.2) := by
    rw [integral_add (integrable_const (1 : ℝ)) hint_off, integral_const, smul_eq_mul, mul_one,
      integral_finsetSum s.offDiag fun p _ ↦
        hint_ind (A p.1 ∩ A p.2) ((hA_meas p.1).inter (hA_meas p.2))]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, add_right_inj]
    exact Finset.sum_congr rfl fun p _ ↦ hint_val _ ((hA_meas p.1).inter (hA_meas p.2))
  rw [hlhs_eq, hrhs_eq] at hmono
  have hsum_pos : 0 < ∑ p ∈ s.offDiag, μ.real (A p.1 ∩ A p.2) := by linarith
  have hex : ∃ p ∈ s.offDiag, 0 < μ.real (A p.1 ∩ A p.2) := by
    by_contra! hle
    exact hsum_pos.not_ge (Finset.sum_nonpos fun p hp ↦ hle p hp)
  obtain ⟨p, hp, hpreal⟩ := hex
  have hp_pos : 0 < μ (A p.1 ∩ A p.2) := by
    rw [Measure.real_def] at hpreal
    exact ENNReal.toReal_pos_iff.mp hpreal |>.1
  rw [Finset.mem_offDiag] at hp
  have hadj := hs.isClique hp.1 hp.2.1 hp.2.2
  rw [ratioGraph_adj] at hadj
  rcases hadj.2 with h12 | h21
  · exact ⟨p.1, p.2, h12, hp_pos⟩
  · exact ⟨p.2, p.1, h21, Set.inter_comm (A p.1) (A p.2) ▸ hp_pos⟩

/-! ### Reduction to `a = b * (b - 1)` -/

/-- Under `d < b`, `gcd(a, b - d) = 1`, and `a ∣ b * d`, `mobiusSet a b a d` contains
`mobiusSet A B A (B - 1)` for some `A, B : ℕ+` with `2 ≤ B` and `A = B * (B - 1)`, via an
explicit positive affine substitution `m ↦ C * m + D`. -/
theorem mobius_reduction {a : ℕ+} {b d : ℤ} (hdb : d < b)
    (hcop : Nat.Coprime a (b - d).natAbs) (hdvd : (a : ℤ) ∣ b * d) :
    ∃ (A B C D : ℕ+), 2 ≤ (B : ℕ) ∧ (A : ℕ) = (B : ℕ) * ((B : ℕ) - 1) ∧
      mobiusSet A (B : ℤ) A ((B : ℤ) - 1) ⊆ mobiusSet a b a d ∧
      (∀ m : ℕ+, (a : ℤ) * ((C : ℤ) * m + D) + b = (b - d) * ((A : ℤ) * m + B) ∧
        (a : ℤ) * ((C : ℤ) * m + D) + d = (b - d) * ((A : ℤ) * m + ((B : ℤ) - 1))) ∧
      (∀ m : ℕ+, ((a : ℚ) * ((C : ℚ) * m + D) + b) / ((a : ℚ) * ((C : ℚ) * m + D) + d) =
        ((A : ℚ) * m + B) / ((A : ℚ) * m + ((B : ℤ) - 1))) := by
  let j : ℤ := Int.gcdA (a : ℤ) (b - d)
  let k : ℤ := Int.gcdB (a : ℤ) (b - d)
  have hgcd : Int.gcd (a : ℤ) (b - d) = 1 := by
    simpa [Int.gcd] using hcop
  have hbez : (a : ℤ) * j + (b - d) * k = 1 := by
    have h := Int.gcd_eq_gcd_ab (a : ℤ) (b - d)
    rw [hgcd] at h
    exact h.symm
  let T : ℤ := ((b * k).natAbs : ℤ) + ((b * j).natAbs : ℤ) + 2
  let B_z : ℤ := (a : ℤ) * T + b * k
  let D_z : ℤ := (b - d) * T - b * j
  have ha1 : (1 : ℤ) ≤ a := by exact_mod_cast a.pos
  have hbd1 : (1 : ℤ) ≤ b - d := by omega
  have hT_nonneg : 0 ≤ T := by positivity
  have haT : T ≤ (a : ℤ) * T := le_mul_of_one_le_left hT_nonneg ha1
  have hbdT : T ≤ (b - d) * T := le_mul_of_one_le_left hT_nonneg hbd1
  have hbk_abs : -((b * k).natAbs : ℤ) ≤ b * k := by omega
  have hbj_abs : b * j ≤ ((b * j).natAbs : ℤ) := by omega
  have hB2 : 2 ≤ B_z := by dsimp only [B_z, T] at *; linarith
  have hD2 : 2 ≤ D_z := by dsimp only [D_z, T] at *; linarith
  have hdvd_B : (a : ℤ) ∣ B_z * (B_z - 1) := by
    have h1 : (a : ℤ) ∣ (b - d) * k - 1 := ⟨-j, by linarith⟩
    have h2 : (a : ℤ) ∣ b * k * ((b - d) * k - 1) := dvd_mul_of_dvd_right h1 (b * k)
    have h3 : b * k * ((b - d) * k - 1) = b * k * (b * k - 1) - (b * d) * k ^ 2 := by ring
    rw [h3] at h2
    have h4 : (a : ℤ) ∣ b * k * (b * k - 1) := by
      have hk2 : (a : ℤ) ∣ (b * d) * k ^ 2 := dvd_mul_of_dvd_left hdvd _
      simpa using dvd_add h2 hk2
    have h5 : B_z * (B_z - 1) =
        b * k * (b * k - 1) + (a : ℤ) * (T * ((a : ℤ) * T + 2 * (b * k) - 1)) := by
      dsimp only [B_z]
      ring
    rw [h5]
    exact dvd_add h4 (dvd_mul_right _ _)
  let J_z : ℤ := B_z * (B_z - 1) / (a : ℤ)
  have haJ : (a : ℤ) * J_z = B_z * (B_z - 1) := Int.mul_ediv_cancel' hdvd_B
  have hBprod_pos : 2 ≤ B_z * (B_z - 1) := by nlinarith
  have hJz_pos : 0 < J_z := by
    have ha_pos : (0 : ℤ) < a := by exact_mod_cast a.pos
    nlinarith
  let J : ℕ+ := ⟨J_z.toNat, by omega⟩
  let A : ℕ+ := a * J
  let B : ℕ+ := ⟨B_z.toNat, by omega⟩
  let C_z : ℤ := (b - d) * J_z
  have hCz_pos : 0 < C_z := mul_pos (by omega) hJz_pos
  let C : ℕ+ := ⟨C_z.toNat, by omega⟩
  let D : ℕ+ := ⟨D_z.toNat, by omega⟩
  have hB_eq : (B : ℤ) = B_z := by change (B_z.toNat : ℤ) = B_z; omega
  have hC_eq : (C : ℤ) = C_z := by change (C_z.toNat : ℤ) = C_z; omega
  have hD_eq : (D : ℤ) = D_z := by change (D_z.toNat : ℤ) = D_z; omega
  have hJ_eq : (J : ℤ) = J_z := by change (J_z.toNat : ℤ) = J_z; omega
  have hA_z : (A : ℤ) = (a : ℤ) * J_z := by
    change ((a * J : ℕ+) : ℤ) = _
    push_cast
    rw [hJ_eq]
  have hB_ge : 2 ≤ (B : ℕ) := by change 2 ≤ B_z.toNat; omega
  have hA_nat : (A : ℕ) = (B : ℕ) * ((B : ℕ) - 1) := by
    have hZ : ((A : ℕ) : ℤ) = ((B : ℕ) : ℤ) * (((B : ℕ) - 1 : ℕ) : ℤ) := by
      have hBsub : (((B : ℕ) - 1 : ℕ) : ℤ) = (B : ℤ) - 1 := by omega
      rw [hBsub, hB_eq]
      change (A : ℤ) = _
      rw [hA_z, haJ]
    exact_mod_cast hZ
  have hint : ∀ m : ℕ+, (a : ℤ) * ((C : ℤ) * m + D) + b = (b - d) * ((A : ℤ) * m + B) ∧
      (a : ℤ) * ((C : ℤ) * m + D) + d = (b - d) * ((A : ℤ) * m + ((B : ℤ) - 1)) := by
    intro m
    have h1 : (a : ℤ) * ((C : ℤ) * m + D) + b = (b - d) * ((A : ℤ) * m + B) := by
      calc (a : ℤ) * ((C : ℤ) * m + D) + b
          = (b - d) * ((a : ℤ) * J_z * m + (a : ℤ) * T) + b * (1 - (a : ℤ) * j) := by
            rw [hC_eq, hD_eq]
            dsimp only [C_z, D_z]
            ring
        _ = (b - d) * ((A : ℤ) * m + (a : ℤ) * T) + b * ((b - d) * k) := by
            rw [hA_z]
            have h1aj : 1 - (a : ℤ) * j = (b - d) * k := by linarith
            rw [h1aj]
        _ = (b - d) * ((A : ℤ) * m + B) := by
            rw [hB_eq]
            dsimp only [B_z]
            ring
    refine ⟨h1, ?_⟩
    linarith
  have hrat : ∀ m : ℕ+,
      ((a : ℚ) * ((C : ℚ) * m + D) + b) / ((a : ℚ) * ((C : ℚ) * m + D) + d) =
        ((A : ℚ) * m + B) / ((A : ℚ) * m + ((B : ℤ) - 1)) := by
    intro m
    obtain ⟨h1, h2⟩ := hint m
    have h1Q : (a : ℚ) * ((C : ℚ) * m + D) + b = (b - d : ℚ) * ((A : ℚ) * m + B) := by
      exact_mod_cast h1
    have h2Q : (a : ℚ) * ((C : ℚ) * m + D) + d =
        (b - d : ℚ) * ((A : ℚ) * m + ((B : ℤ) - 1)) := by
      exact_mod_cast h2
    have hbd_ne : (b - d : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hdb.ne')
    rw [h1Q, h2Q, mul_div_mul_left _ _ hbd_ne]
  have hsub : mobiusSet A (B : ℤ) A ((B : ℤ) - 1) ⊆ mobiusSet a b a d := by
    intro r hr
    rcases (mem_mobiusSet_iff_exists A (B : ℤ) A ((B : ℤ) - 1) r).mp hr with ⟨hr0, hr1, m, rfl⟩
    rw [mem_mobiusSet_iff_exists]
    refine ⟨hr0, hr1, C * m + D, ?_⟩
    have hcast : ((C * m + D : ℕ+) : ℚ) = (C : ℚ) * m + D := by
      change (((C : ℕ) * (m : ℕ) + (D : ℕ) : ℕ) : ℚ) = _
      push_cast
      rfl
    rw [hcast]
    trans ((A : ℚ) * m + B) / ((A : ℚ) * m + ((B : ℤ) - 1))
    · push_cast
      rfl
    · exact (hrat m).symm
  exact ⟨A, B, C, D, hB_ge, hA_nat, hsub, hint, hrat⟩

/-! ### Arbitrarily large cliques in bounded intervals for `a = b * (b - 1)` -/

private lemma mobiusGraph_adj_of_cross_mul {a b u v m : ℕ+}
    (huv : (u : ℕ) * ((a : ℕ) * m + ((b : ℕ) - 1)) = (v : ℕ) * ((a : ℕ) * m + b)) :
    (mobiusGraph a (b : ℤ) a ((b : ℤ) - 1)).Adj u v := by
  have hb1 : 1 ≤ (b : ℕ) := b.pos
  have hne : u ≠ v := by
    intro h
    subst h
    have hu0 : 0 < (u : ℕ) := u.pos
    have hb_lt : (b : ℕ) - 1 < (b : ℕ) := Nat.sub_lt b.pos one_pos
    nlinarith
  have hden_pos : (0 : ℕ) < (a : ℕ) * m + ((b : ℕ) - 1) := by positivity
  have hdenQ : ((a : ℚ) * m + (((b : ℤ) - 1 : ℤ) : ℚ)) ≠ 0 := by
    have hcast : ((a : ℚ) * m + (((b : ℤ) - 1 : ℤ) : ℚ)) =
        (((a : ℕ) * m + ((b : ℕ) - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb1]
      push_cast
      ring
    rw [hcast]
    exact_mod_cast hden_pos.ne'
  have hvQ : (v : ℚ) ≠ 0 := by exact_mod_cast v.ne_zero
  have huvQ : (u : ℚ) * ((a : ℚ) * m + (((b : ℤ) - 1 : ℤ) : ℚ)) =
      ((a : ℚ) * m + ((b : ℤ) : ℚ)) * (v : ℚ) := by
    have h1 : (((u : ℕ) * ((a : ℕ) * m + ((b : ℕ) - 1)) : ℕ) : ℚ) =
        (((v : ℕ) * ((a : ℕ) * m + b) : ℕ) : ℚ) := by
      exact_mod_cast huv
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb1, Nat.cast_mul,
      Nat.cast_add, Nat.cast_mul] at h1
    push_cast at h1 ⊢
    linarith [h1]
  have hdiv : (u : ℚ) / v =
      ((a : ℚ) * m + ((b : ℤ) : ℚ)) / ((a : ℚ) * m + (((b : ℤ) - 1 : ℤ) : ℚ)) :=
    (div_eq_div_iff hvQ hdenQ).mpr huvQ
  have hnum_pos : (0 : ℚ) < (a : ℚ) * m + ((b : ℤ) : ℚ) := by positivity
  have hden_posQ : (0 : ℚ) < (a : ℚ) * m + (((b : ℤ) - 1 : ℤ) : ℚ) := by
    have hcast : ((a : ℚ) * m + (((b : ℤ) - 1 : ℤ) : ℚ)) =
        (((a : ℕ) * m + ((b : ℕ) - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb1]
      push_cast
      ring
    rw [hcast]
    exact_mod_cast hden_pos
  have hrat_pos : (0 : ℚ) < (u : ℚ) / v := by
    rw [hdiv]
    exact div_pos hnum_pos hden_posQ
  have hrat_ne1 : (u : ℚ) / v ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq hvQ] at h1
    exact hne (PNat.coe_injective (by exact_mod_cast h1))
  rw [mobiusGraph_adj]
  exact ⟨hne, Or.inl ((mem_mobiusSet_iff_exists _ _ _ _ _).mpr ⟨hrat_pos, hrat_ne1, m, hdiv⟩)⟩

private lemma cross_mul_of_mem_mobiusSet_pred {a b u w : ℕ+}
    (huw : (u : ℚ) / w ∈ mobiusSet a (b : ℤ) a ((b : ℤ) - 1)) :
    ∃ m : ℕ+, (u : ℕ) * ((a : ℕ) * m + ((b : ℕ) - 1)) = (w : ℕ) * ((a : ℕ) * m + b) := by
  rcases (mem_mobiusSet_iff_exists _ _ _ _ _).mp huw with ⟨-, -, m, hm⟩
  refine ⟨m, ?_⟩
  have hb1 : 1 ≤ (b : ℕ) := b.pos
  have hden_pos : 0 < (a : ℕ) * m + ((b : ℕ) - 1) := by positivity
  have hdenQ : ((a : ℚ) * m + (((b : ℤ) - 1 : ℤ) : ℚ)) ≠ 0 := by
    have hcast : ((a : ℚ) * m + (((b : ℤ) - 1 : ℤ) : ℚ)) =
        (((a : ℕ) * m + ((b : ℕ) - 1) : ℕ) : ℚ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb1]
      push_cast
      ring
    rw [hcast]
    exact_mod_cast hden_pos.ne'
  have hwQ : (w : ℚ) ≠ 0 := by exact_mod_cast w.ne_zero
  have hmulQ := (div_eq_div_iff hwQ hdenQ).mp hm
  have hnatQ : (((u : ℕ) * ((a : ℕ) * m + ((b : ℕ) - 1)) : ℕ) : ℚ) =
      (((w : ℕ) * ((a : ℕ) * m + b) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hb1, Nat.cast_mul,
      Nat.cast_add, Nat.cast_mul]
    push_cast at hmulQ ⊢
    linarith [hmulQ]
  exact_mod_cast hnatQ

/-- When `a = b * (b - 1)`, every interval `{n + 1, ..., n + H_k}` contains a `k`-clique in
`mobiusGraph a b a (b - 1)`. -/
theorem exists_isNClique_interval_of_eq_mul_pred {a b : ℕ+}
    (ha : (a : ℕ) = (b : ℕ) * ((b : ℕ) - 1)) :
    ∀ k : ℕ, 2 ≤ k →
      ∃ H : ℕ+, ∀ n : ℕ, ∃ s : Finset ℕ+,
        (∀ v ∈ s, n + 1 ≤ (v : ℕ) ∧ (v : ℕ) ≤ n + H) ∧
          (mobiusGraph a (b : ℤ) a ((b : ℤ) - 1)).IsNClique k s := by
  have hb2 : 2 ≤ (b : ℕ) := by
    by_contra! hblt
    have hbm1 : (b : ℕ) - 1 = 0 := by omega
    rw [hbm1, mul_zero] at ha
    exact a.ne_zero ha
  let G := mobiusGraph a (b : ℤ) a ((b : ℤ) - 1)
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨a + b, fun n ↦ ?_⟩
    let t : ℕ+ := ⟨n / (a : ℕ) + 1, Nat.succ_pos _⟩
    let v1 : ℕ+ := ⟨(a : ℕ) * t + ((b : ℕ) - 1), by positivity⟩
    let v2 : ℕ+ := ⟨(a : ℕ) * t + b, by positivity⟩
    have hv12 : v1 ≠ v2 := by
      intro h
      have h' := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
      change (a : ℕ) * t + ((b : ℕ) - 1) = (a : ℕ) * t + b at h'
      omega
    have hlt_mul : n < (a : ℕ) * t := by
      change n < (a : ℕ) * (n / (a : ℕ) + 1)
      exact Nat.lt_mul_div_succ n a.pos
    have hle_mul : (a : ℕ) * (n / (a : ℕ)) ≤ n := Nat.mul_div_le n a
    have hv1_lo : n + 1 ≤ (v1 : ℕ) := by
      change n + 1 ≤ (a : ℕ) * t + ((b : ℕ) - 1)
      omega
    have hv1_hi : (v1 : ℕ) ≤ n + (a + b : ℕ+) := by
      change (a : ℕ) * t + ((b : ℕ) - 1) ≤ n + ((a : ℕ) + (b : ℕ))
      change (a : ℕ) * (n / (a : ℕ) + 1) + ((b : ℕ) - 1) ≤ _
      rw [mul_add, mul_one]
      omega
    have hv2_lo : n + 1 ≤ (v2 : ℕ) := by
      change n + 1 ≤ (a : ℕ) * t + b
      omega
    have hv2_hi : (v2 : ℕ) ≤ n + (a + b : ℕ+) := by
      change (a : ℕ) * t + b ≤ n + ((a : ℕ) + (b : ℕ))
      change (a : ℕ) * (n / (a : ℕ) + 1) + b ≤ _
      rw [mul_add, mul_one]
      omega
    have hcross : (v2 : ℕ) * ((a : ℕ) * t + ((b : ℕ) - 1)) =
        (v1 : ℕ) * ((a : ℕ) * t + b) := by
      change ((a : ℕ) * t + b) * ((a : ℕ) * t + ((b : ℕ) - 1)) =
        ((a : ℕ) * t + ((b : ℕ) - 1)) * ((a : ℕ) * t + b)
      ring
    have hadj : G.Adj v2 v1 := mobiusGraph_adj_of_cross_mul hcross
    refine ⟨{v1, v2}, ?_, ?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨hv1_lo, hv1_hi⟩
      · exact ⟨hv2_lo, hv2_hi⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hadj.symm
      · exact hadj
      · exact (hxy rfl).elim
    · exact Finset.card_pair hv12
  | @succ k hk ih =>
    obtain ⟨Hk, hHk⟩ := ih
    let M : ℕ := ∏ h ∈ Finset.Icc 1 (Hk : ℕ), ((b : ℕ) * h + 1)
    have hM_pos : 0 < M := Finset.prod_pos fun _ _ ↦ by positivity
    have hM_mod : M % (b : ℕ) = 1 := by
      have hprod : ∀ s : Finset ℕ, (∏ h ∈ s, ((b : ℕ) * h + 1)) % (b : ℕ) = 1 := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [Nat.mod_eq_of_lt hb2]
        | @insert x s hxs ihs =>
          rw [Finset.prod_insert hxs, Nat.mul_mod, ihs]
          have hx : ((b : ℕ) * x + 1) % (b : ℕ) = 1 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb2]
          rw [hx, one_mul, Nat.mod_eq_of_lt hb2]
      exact hprod _
    let r : ℕ := M / (b : ℕ)
    have hbr : (b : ℕ) * r + 1 = M := by
      have hdiv := Nat.div_add_mod M (b : ℕ)
      rw [hM_mod] at hdiv
      exact hdiv
    let n0 : ℕ := ((b : ℕ) - 1) * r
    obtain ⟨s, hs_int, hs_clique⟩ := hHk n0
    let F : ℕ := (M + (Hk : ℕ))!
    have hF_pos : 0 < F := Nat.factorial_pos _
    let P : ℕ := (a : ℕ) * (b : ℕ) * F
    have hP_pos : 0 < P := by positivity
    let Hnext : ℕ+ := ⟨P + (a : ℕ) * r + (b : ℕ) * (Hk : ℕ), by positivity⟩
    refine ⟨Hnext, fun n ↦ ?_⟩
    let l : ℕ := n / P + 1
    have hl_pos : 0 < l := Nat.succ_pos _
    let nl : ℕ := (b : ℕ) * F * l + r
    let v0 : ℕ+ := ⟨(a : ℕ) * nl + ((b : ℕ) - 1), by positivity⟩
    let f : ℕ+ → ℕ+ := fun u ↦ ⟨(a : ℕ) * nl + (b : ℕ) * ((u : ℕ) - n0), by positivity⟩
    have hf_inj : Set.InjOn f s := by
      intro u hu w hw hfw
      have hu_lo : n0 + 1 ≤ (u : ℕ) := (hs_int u hu).1
      have hw_lo : n0 + 1 ≤ (w : ℕ) := (hs_int w hw).1
      have hfw' := congrArg (fun x : ℕ+ ↦ (x : ℕ)) hfw
      change (a : ℕ) * nl + (b : ℕ) * ((u : ℕ) - n0) =
        (a : ℕ) * nl + (b : ℕ) * ((w : ℕ) - n0) at hfw'
      have hsub : (u : ℕ) - n0 = (w : ℕ) - n0 :=
        Nat.eq_of_mul_eq_mul_left b.pos (by omega)
      exact PNat.coe_injective (by omega)
    have hv0_not_mem : v0 ∉ s.image f := by
      intro hv0
      rw [Finset.mem_image] at hv0
      obtain ⟨u, hu, hfu⟩ := hv0
      have hu_lo : n0 + 1 ≤ (u : ℕ) := (hs_int u hu).1
      have hfu' := congrArg (fun x : ℕ+ ↦ (x : ℕ)) hfu
      change (a : ℕ) * nl + (b : ℕ) * ((u : ℕ) - n0) =
        (a : ℕ) * nl + ((b : ℕ) - 1) at hfu'
      have h1 : (b : ℕ) * ((u : ℕ) - n0) = (b : ℕ) - 1 := by omega
      have h2 : (b : ℕ) ≤ (b : ℕ) * ((u : ℕ) - n0) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hv0_adj : ∀ u ∈ s, G.Adj v0 (f u) := by
      intro u hu
      have hu_bnd := hs_int u hu
      let h : ℕ := (u : ℕ) - n0 - 1
      have hh_le : h ≤ Hk := by omega
      have h_add : (u : ℕ) - n0 = h + 1 := by omega
      have hdvd_M : (b : ℕ) * h + 1 ∣ M := by
        rcases eq_or_lt_of_le (Nat.zero_le h) with h0 | hpos
        · rw [← h0, mul_zero, zero_add]
          exact one_dvd M
        · exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hpos, hh_le⟩)
      have hbh_le : (b : ℕ) * h + 1 ≤ M + Hk := by
        have := Nat.le_of_dvd hM_pos hdvd_M
        omega
      have hdvd_F : (b : ℕ) * h + 1 ∣ F :=
        Nat.dvd_factorial (by positivity) hbh_le
      have hF_self : M + (Hk : ℕ) ≤ F := Nat.self_le_factorial _
      have hbl : 2 * (M + (Hk : ℕ)) ≤ (b : ℕ) * F * l :=
        (Nat.mul_le_mul hb2 hF_self).trans (Nat.le_mul_of_pos_right _ hl_pos)
      have hnl_ge : h < nl := by
        calc h ≤ (Hk : ℕ) := hh_le
          _ < 2 * (M + (Hk : ℕ)) := by omega
          _ ≤ (b : ℕ) * F * l := hbl
          _ ≤ nl := Nat.le_add_right _ _
      have hdvd_mul : (b : ℕ) * h + 1 ∣ (b : ℕ) * (nl - h) := by
        have heq : (b : ℕ) * (nl - h) + ((b : ℕ) * h + 1) =
            (b : ℕ) * (b : ℕ) * F * l + M := by
          have h1 : (b : ℕ) * (nl - h) + (b : ℕ) * h = (b : ℕ) * nl := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hnl_ge.le]
          dsimp only [nl] at h1
          linarith [hbr]
        have hdvd_sum : (b : ℕ) * h + 1 ∣ (b : ℕ) * (b : ℕ) * F * l + M :=
          dvd_add
            (hdvd_F.trans (dvd_mul_of_dvd_left (dvd_mul_left F ((b : ℕ) * (b : ℕ))) l)) hdvd_M
        rw [← heq] at hdvd_sum
        exact (Nat.dvd_add_left (dvd_refl _)).mp hdvd_sum
      have hcop_bh : Nat.Coprime ((b : ℕ) * h + 1) (b : ℕ) := by
        have : Nat.Coprime (b : ℕ) ((b : ℕ) * h + 1) := by simp
        exact this.symm
      have hdvd_sub : (b : ℕ) * h + 1 ∣ nl - h := hcop_bh.dvd_of_dvd_mul_left hdvd_mul
      let mh_nat : ℕ := (nl - h) / ((b : ℕ) * h + 1)
      have hmh_pos : 0 < mh_nat := by
        have hsum : (b : ℕ) * h + 1 + h ≤ nl := by
          have hadd : (b : ℕ) * F * l ≤ nl := Nat.le_add_right _ _
          linarith [hbh_le, hh_le, hbl, hadd]
        exact Nat.div_pos (by omega) (by positivity)
      let mh : ℕ+ := ⟨mh_nat, hmh_pos⟩
      have hnl_mh : nl = ((b : ℕ) * h + 1) * mh + h := by
        have := Nat.mul_div_cancel' hdvd_sub
        change ((b : ℕ) * h + 1) * (mh : ℕ) = nl - h at this
        omega
      have hfu_eq : ((f u : ℕ) : ℕ) = ((b : ℕ) * h + 1) * ((a : ℕ) * mh + b) := by
        change (a : ℕ) * nl + (b : ℕ) * ((u : ℕ) - n0) = _
        rw [h_add, hnl_mh]
        have ha_add : (a : ℕ) + (b : ℕ) = (b : ℕ) * (b : ℕ) := by
          rw [ha]
          have hb1 : 1 ≤ (b : ℕ) := b.pos
          zify [hb1]
          ring
        calc (a : ℕ) * (((b : ℕ) * h + 1) * (mh : ℕ) + h) + (b : ℕ) * (h + 1)
            = ((b : ℕ) * h + 1) * ((a : ℕ) * (mh : ℕ)) + ((a : ℕ) + (b : ℕ)) * h + (b : ℕ) := by
              ring
          _ = ((b : ℕ) * h + 1) * ((a : ℕ) * (mh : ℕ)) + (b : ℕ) * (b : ℕ) * h + (b : ℕ) := by
              rw [ha_add]
          _ = ((b : ℕ) * h + 1) * ((a : ℕ) * (mh : ℕ) + (b : ℕ)) := by ring
      have hv0_eq : ((v0 : ℕ) : ℕ) = ((b : ℕ) * h + 1) * ((a : ℕ) * mh + ((b : ℕ) - 1)) := by
        change (a : ℕ) * nl + ((b : ℕ) - 1) = _
        rw [hnl_mh]
        calc (a : ℕ) * (((b : ℕ) * h + 1) * (mh : ℕ) + h) + ((b : ℕ) - 1)
            = ((b : ℕ) * h + 1) * ((a : ℕ) * (mh : ℕ)) + (a : ℕ) * h + ((b : ℕ) - 1) := by
              ring
          _ = ((b : ℕ) * h + 1) * ((a : ℕ) * (mh : ℕ)) +
                (b : ℕ) * ((b : ℕ) - 1) * h + ((b : ℕ) - 1) := by
              rw [ha]
          _ = ((b : ℕ) * h + 1) * ((a : ℕ) * (mh : ℕ) + ((b : ℕ) - 1)) := by ring
      have hcross : ((f u : ℕ) : ℕ) * ((a : ℕ) * mh + ((b : ℕ) - 1)) =
          (v0 : ℕ) * ((a : ℕ) * mh + b) := by
        rw [hfu_eq, hv0_eq]
        ring
      exact (mobiusGraph_adj_of_cross_mul hcross).symm
    have hf_adj : ∀ u ∈ s, ∀ w ∈ s, u ≠ w → G.Adj (f u) (f w) := by
      suffices hdir : ∀ u ∈ s, ∀ w ∈ s,
          (u : ℚ) / w ∈ mobiusSet a (b : ℤ) a ((b : ℤ) - 1) → G.Adj (f u) (f w) by
        intro u hu w hw hne
        have hadj := hs_clique.isClique hu hw hne
        rw [mobiusGraph_adj] at hadj
        rcases hadj.2 with h1 | h2
        · exact hdir u hu w hw h1
        · exact (hdir w hw u hu h2).symm
      intro u hu w hw huw
      obtain ⟨m, hmulN⟩ := cross_mul_of_mem_mobiusSet_pred huw
      have hu_bnd := hs_int u hu
      have hw_bnd := hs_int w hw
      have hcop_xy : Nat.Coprime ((a : ℕ) * m + b) ((a : ℕ) * m + ((b : ℕ) - 1)) := by
        have heq : (a : ℕ) * m + b = ((a : ℕ) * m + ((b : ℕ) - 1)) + 1 := by omega
        rw [heq]
        exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
      have hdvd_u : (a : ℕ) * m + b ∣ (u : ℕ) :=
        hcop_xy.dvd_of_dvd_mul_right ⟨w, by linarith⟩
      let g : ℕ := (u : ℕ) / ((a : ℕ) * m + b)
      have hu_eq : (u : ℕ) = g * ((a : ℕ) * m + b) := (Nat.div_mul_cancel hdvd_u).symm
      have hw_eq : (w : ℕ) = g * ((a : ℕ) * m + ((b : ℕ) - 1)) := by
        have hpos : 0 < (a : ℕ) * m + b := by positivity
        have h1 : (w : ℕ) * ((a : ℕ) * m + b) =
            g * ((a : ℕ) * m + ((b : ℕ) - 1)) * ((a : ℕ) * m + b) := by
          calc (w : ℕ) * ((a : ℕ) * m + b)
              = (u : ℕ) * ((a : ℕ) * m + ((b : ℕ) - 1)) := hmulN.symm
            _ = g * ((a : ℕ) * m + b) * ((a : ℕ) * m + ((b : ℕ) - 1)) := by rw [hu_eq]
            _ = g * ((a : ℕ) * m + ((b : ℕ) - 1)) * ((a : ℕ) * m + b) := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos h1
      have hg_eq : g = (u : ℕ) - (w : ℕ) := by
        have hb1 : 1 ≤ (b : ℕ) := b.pos
        have hle : g * ((a : ℕ) * m + ((b : ℕ) - 1)) ≤ g * ((a : ℕ) * m + b) :=
          Nat.mul_le_mul_left g (by omega)
        have hsub : g * ((a : ℕ) * m + b) - g * ((a : ℕ) * m + ((b : ℕ) - 1)) = g := by
          zify [hb1, hle]
          ring
        rw [hu_eq, hw_eq, hsub]
      have hg_pos : 0 < g := by
        have hlt_fac : (a : ℕ) * m + ((b : ℕ) - 1) < (a : ℕ) * m + b := by omega
        have hpos_fac : 0 < (a : ℕ) * m + ((b : ℕ) - 1) := by positivity
        have hwu : (w : ℕ) < (u : ℕ) := by nlinarith [u.pos, w.pos]
        omega
      have hg_le : g ≤ M + Hk := by omega
      have hdvd_F : g ∣ F := Nat.dvd_factorial hg_pos hg_le
      let m' : ℕ+ := ⟨(F / g) * l + m, by positivity⟩
      have ha_z : (a : ℤ) = (b : ℤ) * ((b : ℤ) - 1) := by
        have hb1 : 1 ≤ (b : ℕ) := b.pos
        zify [hb1] at ha
        exact ha
      have hF_g : (F : ℤ) = (g : ℤ) * ((F / g : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd_F).symm
      have hfu_z : ((f u : ℕ) : ℤ) = (b : ℤ) * g * ((a : ℤ) * m' + b) := by
        have h1 : ((f u : ℕ) : ℤ) = (a : ℤ) * nl + (b : ℤ) * ((u : ℤ) - n0) := by
          change (((a : ℕ) * nl + (b : ℕ) * ((u : ℕ) - n0) : ℕ) : ℤ) = _
          have hlo : n0 ≤ (u : ℕ) := by omega
          zify [hlo]
        have hu_z : (u : ℤ) = (g : ℤ) * ((a : ℤ) * m + b) := by exact_mod_cast hu_eq
        have hm'_z : (m' : ℤ) = ((F / g : ℕ) : ℤ) * l + m := by
          change (((F / g) * l + (m : ℕ) : ℕ) : ℤ) = _
          push_cast
          rfl
        have hnl_z : (nl : ℤ) = (b : ℤ) * F * l + r := by
          dsimp only [nl]
          push_cast
          rfl
        have hn0_z : (n0 : ℤ) = ((b : ℤ) - 1) * r := by
          have hb1 : 1 ≤ (b : ℕ) := b.pos
          dsimp only [n0]
          zify [hb1]
        rw [h1, hnl_z, hn0_z, hu_z, hm'_z]
        calc (a : ℤ) * ((b : ℤ) * F * l + r) +
              (b : ℤ) * (g * ((a : ℤ) * m + b) - ((b : ℤ) - 1) * r)
            = (a : ℤ) * (b : ℤ) * F * l + ((a : ℤ) - (b : ℤ) * ((b : ℤ) - 1)) * r +
                (b : ℤ) * g * ((a : ℤ) * m + b) := by ring
          _ = (a : ℤ) * (b : ℤ) * (g * ((F / g : ℕ) : ℤ)) * l + 0 +
                (b : ℤ) * g * ((a : ℤ) * m + b) := by rw [ha_z, hF_g]; ring
          _ = (b : ℤ) * g * ((a : ℤ) * (((F / g : ℕ) : ℤ) * l + m) + b) := by ring
      have hfw_z : ((f w : ℕ) : ℤ) = (b : ℤ) * g * ((a : ℤ) * m' + ((b : ℤ) - 1)) := by
        have h1 : ((f w : ℕ) : ℤ) = (a : ℤ) * nl + (b : ℤ) * ((w : ℤ) - n0) := by
          change (((a : ℕ) * nl + (b : ℕ) * ((w : ℕ) - n0) : ℕ) : ℤ) = _
          have hlo : n0 ≤ (w : ℕ) := by omega
          zify [hlo]
        have hw_z : (w : ℤ) = (g : ℤ) * ((a : ℤ) * m + ((b : ℤ) - 1)) := by
          have hb1 : 1 ≤ (b : ℕ) := b.pos
          zify [hb1] at hw_eq
          exact hw_eq
        have hm'_z : (m' : ℤ) = ((F / g : ℕ) : ℤ) * l + m := by
          change (((F / g) * l + (m : ℕ) : ℕ) : ℤ) = _
          push_cast
          rfl
        have hnl_z : (nl : ℤ) = (b : ℤ) * F * l + r := by
          dsimp only [nl]
          push_cast
          rfl
        have hn0_z : (n0 : ℤ) = ((b : ℤ) - 1) * r := by
          have hb1 : 1 ≤ (b : ℕ) := b.pos
          dsimp only [n0]
          zify [hb1]
        rw [h1, hnl_z, hn0_z, hw_z, hm'_z]
        calc (a : ℤ) * ((b : ℤ) * F * l + r) +
              (b : ℤ) * (g * ((a : ℤ) * m + ((b : ℤ) - 1)) - ((b : ℤ) - 1) * r)
            = (a : ℤ) * (b : ℤ) * F * l + ((a : ℤ) - (b : ℤ) * ((b : ℤ) - 1)) * r +
                (b : ℤ) * g * ((a : ℤ) * m + ((b : ℤ) - 1)) := by ring
          _ = (a : ℤ) * (b : ℤ) * (g * ((F / g : ℕ) : ℤ)) * l + 0 +
                (b : ℤ) * g * ((a : ℤ) * m + ((b : ℤ) - 1)) := by rw [ha_z, hF_g]; ring
          _ = (b : ℤ) * g * ((a : ℤ) * (((F / g : ℕ) : ℤ) * l + m) + ((b : ℤ) - 1)) := by ring
      have hcrossZ : ((f u : ℕ) : ℤ) * ((a : ℤ) * m' + ((b : ℤ) - 1)) =
          ((f w : ℕ) : ℤ) * ((a : ℤ) * m' + b) := by
        rw [hfu_z, hfw_z]
        ring
      have hcrossN : (f u : ℕ) * ((a : ℕ) * m' + ((b : ℕ) - 1)) =
          (f w : ℕ) * ((a : ℕ) * m' + b) := by
        have hb1 : 1 ≤ (b : ℕ) := b.pos
        have hb_cast : (((b : ℕ) - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub hb1
        rw [← hb_cast] at hcrossZ
        exact_mod_cast hcrossZ
      exact mobiusGraph_adj_of_cross_mul hcrossN
    refine ⟨insert v0 (s.image f), ?_, ?_, ?_⟩
    · have hPl_lo : n + 1 ≤ P * l := Nat.lt_mul_div_succ n hP_pos
      have hPl_hi : P * l ≤ n + P := by
        dsimp only [l]
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_div_le n P) P
      have ha_nl : (a : ℕ) * nl = P * l + (a : ℕ) * r := by
        dsimp only [P, nl]
        ring
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_image] at hv
      rcases hv with rfl | ⟨u, hu, rfl⟩
      · constructor
        · change n + 1 ≤ (a : ℕ) * nl + ((b : ℕ) - 1)
          omega
        · change (a : ℕ) * nl + ((b : ℕ) - 1) ≤ n + (P + (a : ℕ) * r + (b : ℕ) * (Hk : ℕ))
          have hHk_pos : 1 ≤ (Hk : ℕ) := Hk.pos
          have hb_le : (b : ℕ) ≤ (b : ℕ) * (Hk : ℕ) := Nat.le_mul_of_pos_right _ hHk_pos
          omega
      · have hu_bnd := hs_int u hu
        constructor
        · change n + 1 ≤ (a : ℕ) * nl + (b : ℕ) * ((u : ℕ) - n0)
          omega
        · change (a : ℕ) * nl + (b : ℕ) * ((u : ℕ) - n0) ≤
            n + (P + (a : ℕ) * r + (b : ℕ) * (Hk : ℕ))
          have hle : (b : ℕ) * ((u : ℕ) - n0) ≤ (b : ℕ) * (Hk : ℕ) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe] at hx hy
      rcases hx with rfl | ⟨u, hu, rfl⟩ <;> rcases hy with rfl | ⟨w, hw, rfl⟩
      · exact (hxy rfl).elim
      · exact hv0_adj w hw
      · exact (hv0_adj u hu).symm
      · have huw : u ≠ w := fun h ↦ hxy (congrArg f h)
        exact hf_adj u hu w hw huw
    · rw [Finset.card_insert_of_notMem hv0_not_mem, Finset.card_image_of_injOn hf_inj,
        hs_clique.card_eq]

/-- When `a = b * (b - 1)`, `(mobiusGraph a b a (b - 1)).ecliqueNum = ⊤`. -/
theorem ecliqueNum_mobiusGraph_eq_top_of_eq_mul_pred {a b : ℕ+}
    (ha : (a : ℕ) = (b : ℕ) * ((b : ℕ) - 1)) :
    (mobiusGraph a (b : ℤ) a ((b : ℤ) - 1)).ecliqueNum = ⊤ := by
  rw [ecliqueNum_eq_top_iff_forall_exists_isNClique]
  intro k
  rcases lt_or_ge k 2 with hk2 | hk2
  · obtain ⟨H, hH⟩ := exists_isNClique_interval_of_eq_mul_pred ha 2 le_rfl
    obtain ⟨s, -, hs⟩ := hH 0
    have hcard_le : k ≤ s.card := by rw [hs.card_eq]; omega
    obtain ⟨t, hts, ht_card⟩ := Finset.exists_subset_card_eq hcard_le
    refine ⟨t, hs.isClique.subset hts, ht_card⟩
  · obtain ⟨H, hH⟩ := exists_isNClique_interval_of_eq_mul_pred ha k hk2
    obtain ⟨s, -, hs⟩ := hH 0
    exact ⟨s, hs⟩

/-! ### Sufficiency of `a ∣ lcm(b, d)` and `(iii) ⇒ (i)` -/

private theorem ecliqueNum_mobiusGraph_eq_top_of_lt_of_dvd_lcm (a : ℕ+) {b d : ℤ}
    (hdb : d < b) (hdvd : (a : ℤ) ∣ (Int.lcm b d : ℤ)) :
    (mobiusGraph a b a d).ecliqueNum = ⊤ := by
  let g : ℕ := Nat.gcd a (Nat.gcd b.natAbs d.natAbs)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ a.pos
  let gPN : ℕ+ := ⟨g, hg_pos⟩
  have hg_dvd_a : g ∣ (a : ℕ) := Nat.gcd_dvd_left _ _
  have hg_dvd_b : (g : ℤ) ∣ b :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_right (a : ℕ) _).trans (Nat.gcd_dvd_left b.natAbs d.natAbs))
  have hg_dvd_d : (g : ℤ) ∣ d :=
    Int.natCast_dvd.mpr ((Nat.gcd_dvd_right (a : ℕ) _).trans (Nat.gcd_dvd_right b.natAbs d.natAbs))
  have ha'_pos : 0 < (a : ℕ) / g := Nat.div_pos (Nat.le_of_dvd a.pos hg_dvd_a) hg_pos
  let a' : ℕ+ := ⟨(a : ℕ) / g, ha'_pos⟩
  let b' : ℤ := b / (g : ℤ)
  let d' : ℤ := d / (g : ℤ)
  have ha_mul : gPN * a' = a := PNat.coe_injective (Nat.mul_div_cancel' hg_dvd_a)
  have hb_mul : (gPN : ℤ) * b' = b := Int.mul_ediv_cancel' hg_dvd_b
  have hd_mul : (gPN : ℤ) * d' = d := Int.mul_ediv_cancel' hg_dvd_d
  have hgraph_eq : mobiusGraph a b a d = mobiusGraph a' b' a' d' := by
    conv_lhs => rw [← ha_mul, ← hb_mul, ← hd_mul]
    exact mobiusGraph_div_gcd a' gPN b' d'
  have hdb' : d' < b' := by
    have hgZ : (0 : ℤ) < gPN := by exact_mod_cast hg_pos
    nlinarith
  have hdvd_lcm' : (a' : ℤ) ∣ (Int.lcm b' d' : ℤ) := by
    have ha_nat : (a : ℕ) = g * a' := congrArg (fun x : ℕ+ ↦ (x : ℕ)) ha_mul.symm
    have hb_nat : b.natAbs = g * b'.natAbs := by
      rw [← hb_mul, Int.natAbs_mul]
      simp [gPN]
    have hd_nat : d.natAbs = g * d'.natAbs := by
      rw [← hd_mul, Int.natAbs_mul]
      simp [gPN]
    have hlcm_eq : Int.lcm b d = g * Int.lcm b' d' := by
      rw [Int.lcm_def, Int.lcm_def, hb_nat, hd_nat, Nat.lcm_mul_left]
    have ha_lcm : g * (a' : ℕ) ∣ g * Int.lcm b' d' := by
      rw [← ha_nat, ← hlcm_eq]
      exact Int.ofNat_dvd.mp hdvd
    exact Int.natCast_dvd_natCast.mpr ((Nat.mul_dvd_mul_iff_left hg_pos).mp ha_lcm)
  have hgcd' : Nat.gcd (a' : ℕ) (Nat.gcd b'.natAbs d'.natAbs) = 1 := by
    have hmul : g * Nat.gcd (a' : ℕ) (Nat.gcd b'.natAbs d'.natAbs) = g := by
      have ha_nat : (a : ℕ) = g * a' := congrArg (fun x : ℕ+ ↦ (x : ℕ)) ha_mul.symm
      have hb_nat : b.natAbs = g * b'.natAbs := by
        rw [← hb_mul, Int.natAbs_mul]
        simp [gPN]
      have hd_nat : d.natAbs = g * d'.natAbs := by
        rw [← hd_mul, Int.natAbs_mul]
        simp [gPN]
      rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, ← ha_nat, ← hb_nat, ← hd_nat]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hmul)
  have hcop' : Nat.Coprime (a' : ℕ) (b' - d').natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpa hpbd ↦ ?_
    have hp_lcm : p ∣ Nat.lcm b'.natAbs d'.natAbs :=
      dvd_trans hpa (Int.ofNat_dvd.mp hdvd_lcm')
    have hp_mul : p ∣ b'.natAbs * d'.natAbs :=
      dvd_trans hp_lcm (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
    have hp_bdZ : (p : ℤ) ∣ b' - d' := Int.natCast_dvd.mpr hpbd
    have hboth : p ∣ b'.natAbs ∧ p ∣ d'.natAbs := by
      rcases hp.dvd_mul.mp hp_mul with hpb | hpd
      · have hpbZ : (p : ℤ) ∣ b' := Int.natCast_dvd.mpr hpb
        have hpdZ : (p : ℤ) ∣ d' := by simpa using dvd_sub hpbZ hp_bdZ
        exact ⟨hpb, Int.natCast_dvd.mp hpdZ⟩
      · have hpdZ : (p : ℤ) ∣ d' := Int.natCast_dvd.mpr hpd
        have hpbZ : (p : ℤ) ∣ b' := by simpa using dvd_add hp_bdZ hpdZ
        exact ⟨Int.natCast_dvd.mp hpbZ, hpd⟩
    have hp_gcd : p ∣ Nat.gcd (a' : ℕ) (Nat.gcd b'.natAbs d'.natAbs) :=
      Nat.dvd_gcd hpa (Nat.dvd_gcd hboth.1 hboth.2)
    rw [hgcd'] at hp_gcd
    exact hp.not_dvd_one hp_gcd
  have hdvd_mul' : (a' : ℤ) ∣ b' * d' := by
    have hlcm_dvd : Int.lcm b' d' ∣ (b' * d').natAbs := by
      rw [Int.lcm_def, Int.natAbs_mul]
      exact Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    exact hdvd_lcm'.trans (Int.natCast_dvd.mpr hlcm_dvd)
  obtain ⟨A, B, -, -, -, hAB, hsub, -, -⟩ := mobius_reduction hdb' hcop' hdvd_mul'
  rw [hgraph_eq, eq_top_iff]
  have hmono : mobiusGraph A (B : ℤ) A ((B : ℤ) - 1) ≤ mobiusGraph a' b' a' d' := by
    rw [mobiusGraph_def, mobiusGraph_def]
    exact ratioGraph_mono hsub
  rw [← ecliqueNum_mobiusGraph_eq_top_of_eq_mul_pred hAB]
  exact SimpleGraph.ecliqueNum_mono hmono

/-- If `b ≠ d` and `a ∣ lcm(b, d)`, then `(mobiusGraph a b a d).ecliqueNum = ⊤`. -/
theorem ecliqueNum_mobiusGraph_eq_top_of_dvd_lcm (a : ℕ+) {b d : ℤ}
    (hbd : b ≠ d) (hdvd : (a : ℤ) ∣ (Int.lcm b d : ℤ)) :
    (mobiusGraph a b a d).ecliqueNum = ⊤ := by
  rcases lt_or_gt_of_ne hbd with hlt | hgt
  · rw [mobiusGraph_swap_bd]
    have hdvd' : (a : ℤ) ∣ (Int.lcm d b : ℤ) := by
      rw [Int.lcm_def, Nat.lcm_comm, ← Int.lcm_def]
      exact hdvd
    exact ecliqueNum_mobiusGraph_eq_top_of_lt_of_dvd_lcm a hlt hdvd'
  · exact ecliqueNum_mobiusGraph_eq_top_of_lt_of_dvd_lcm a hgt hdvd

/-- If `b ≠ d` and `a ∣ lcm(b, d)`, then `mobiusSet a b a d` is a set of measurable multiplicative
recurrence (in any universe `u`). -/
theorem isMultRecurrent_mobiusSet_of_eq_of_dvd_lcm.{u} {a : ℕ+} {b d : ℤ}
    (hbd : b ≠ d) (hdvd : (a : ℤ) ∣ (Int.lcm b d : ℤ)) :
    IsMultRecurrent.{u} (mobiusSet a b a d) := by
  refine isMultRecurrent_of_ecliqueNum_eq_top.{u} (mobiusSet_subset a b a d) ?_
  rw [← mobiusGraph_def]
  exact ecliqueNum_mobiusGraph_eq_top_of_dvd_lcm a hbd hdvd

/-- Let `a, c : ℕ+` and `b, d : ℤ`. If `R_{a,b,c,d}` is non-empty, then measurable multiplicative
recurrence (in universe `u`), topological multiplicative recurrence, and the divisibility condition
`a = c ∧ a ∣ lcm(b, d)` are pairwise equivalent. -/
theorem mobiusSet_recurrent_tfae.{u} {a c : ℕ+} {b d : ℤ}
    (hne : (mobiusSet a b c d).Nonempty) :
    List.TFAE [IsMultRecurrent.{u} (mobiusSet a b c d),
      IsTopMultRecurrent (mobiusSet a b c d),
      a = c ∧ (a : ℤ) ∣ (Int.lcm b d : ℤ)] := by
  tfae_have 1 → 2 := fun h ↦ h.isTopMultRecurrent
  tfae_have 2 → 3 := fun h ↦ h.eq_and_dvd_lcm_of_mobiusSet
  tfae_have 3 → 1 := by
    rintro ⟨rfl, hdvd⟩
    have hbd : b ≠ d := by
      rcases (mobiusSet_nonempty_iff a a b d).mp hne with h | h
      · exact False.elim (h rfl)
      · exact h
    exact isMultRecurrent_mobiusSet_of_eq_of_dvd_lcm.{u} hbd hdvd
  tfae_finish

/-- The set `R_{6,3,6,2} = {(6n + 3) / (6n + 2) : n ∈ ℕ+}` is a set of multiplicative recurrence
(in any universe `u`). -/
theorem mobiusSet_6_3_6_2_isMultRecurrent.{u} : IsMultRecurrent.{u} (mobiusSet 6 3 6 2) :=
  isMultRecurrent_mobiusSet_of_eq_of_dvd_lcm.{u} (by decide) (by decide)

end Papers.arxiv_2409_12936
