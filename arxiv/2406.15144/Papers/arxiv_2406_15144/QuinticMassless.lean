module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Sergej Parkhomenko,
   "Conformal bootstrap and Heterotic string Gepner models", arXiv:2406.15144 (v1),
   https://arxiv.org/abs/2406.15144. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15144.MutualLocality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.CosetMinimum

/-!
# General Critical Massless Matter Classification and Discrepancy Disproofs (`arXiv:2406.15144v1`)

Formalizes Section 8.1 (`version_14.tex:800–919`) of Alexander Belavin and Sergej Parkhomenko,
*"Conformal bootstrap and Heterotic string Gepner models"* (`arXiv:2406.15144v1`), under standard
Lean axioms:
* Lattice norm lower bounds on the conjugacy classes `[0]`, `[V]`, `[S]`, `[C]` of `D_2` and
  `D_5`.
* Unitarity bounds `(7.UnitL)`, `(7.UnitR)` and full classification of massless NS physical left
  movers (`(7.ScalL)`: chiral/anti-chiral scalars `Q_L = ±1` and spacetime vector bosons `Q_L = 0`)
  and massless NS physical right movers (`(8.27)`, `(8.27bar)`, `(7.Sing1)`, `(7.Sing2)`), bridged
  to `LieSuperalgebra.N2Superconformal.NSUnitaryRepresentation`.
* Exact `E_6` dual-lattice membership and real weight realization of the `27` highest weight
  `(0, 2/√3)` and `\bar{27}` weight `(e₁, 1/√3)`.
* Formal disproofs `bar27_deltaR_int_eq_one_false` (`version_14.tex:863`, `\bar{27}` claimed
  `Δ_{R,int} = 1` vs true `1/2`) and `shift_rightInner_self_identity_false` (`version_14.tex:741`,
  `\vec{\mu}_R · \vec{\mu}_R` typo for `\vec{\mu}_R · \tilde{\vec{\mu}}_R`).
-/

public section

namespace Papers.arxiv_2406_15144

open TauCeti.IntegralLattice IntegralLattice Superconformal

/-! ### 1. `D_n` Lattice Norm Lower Bounds on `[0]`, `[V]`, `[S]`, `[C]` -/

section LatticeNormBounds

private theorem int_mul_self_sub_even (z : ℤ) : Even (z * z - z) := by
  rcases Int.even_or_odd z with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨2 * m * m - m, by ring⟩
  · exact ⟨2 * m * m + m, by ring⟩

/-- Any nonzero vector in `(checkerboardLattice n).carrier` has squared Euclidean norm at least
`2`. -/
theorem two_le_sum_mul_self_of_mem_checkerboardCarrier {n : ℕ} {x : Fin n → ℚ}
    (hx : x ∈ (checkerboardLattice n).carrier) (hne : x ≠ 0) :
    2 ≤ ∑ i : Fin n, x i * x i := by
  obtain ⟨hint, m, hm⟩ := (mem_checkerboardLattice_carrier_iff x).mp hx
  choose z hz using hint
  have hsum_cast : ((∑ i : Fin n, z i : ℤ) : ℚ) = ((2 * m : ℤ) : ℚ) := by
    push_cast
    simpa [hz] using hm
  have hsum_even : Even (∑ i : Fin n, z i) := ⟨m, by
    have hZ : ∑ i : Fin n, z i = 2 * m := by exact_mod_cast hsum_cast
    omega⟩
  have hdiff_even : ∀ s : Finset (Fin n), Even (∑ i ∈ s, (z i * z i - z i)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (int_mul_self_sub_even (z a)).add ih
  have hsq_even : Even (∑ i : Fin n, z i * z i) := by
    have hsplit : ∑ i : Fin n, z i * z i =
        (∑ i : Fin n, (z i * z i - z i)) + ∑ i : Fin n, z i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]
    exact (hdiff_even Finset.univ).add hsum_even
  have hne_idx : ∃ i : Fin n, z i ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hne
    ext i
    simp [hz i, hzero i]
  obtain ⟨i₀, hi₀⟩ := hne_idx
  have hi₀_pos : 0 < z i₀ * z i₀ := mul_self_pos.mpr hi₀
  have hterm_nonneg : ∀ i ∈ Finset.univ, (0 : ℤ) ≤ z i * z i := fun i _ ↦ mul_self_nonneg _
  have hpos : 0 < ∑ i : Fin n, z i * z i :=
    Finset.sum_pos' hterm_nonneg ⟨i₀, Finset.mem_univ i₀, hi₀_pos⟩
  obtain ⟨k, hk⟩ := hsq_even
  have hk_pos : 1 ≤ k := by omega
  have hnorm_Z : 2 ≤ ∑ i : Fin n, z i * z i := by omega
  have hcast : ∑ i : Fin n, x i * x i = ((∑ i : Fin n, z i * z i : ℤ) : ℚ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hz i]
  rw [hcast]
  exact_mod_cast hnorm_Z

/-- Any vector in the `D_n` vector coset `[V]` has squared Euclidean norm at least `1`. -/
theorem one_le_sum_mul_self_of_sub_checkerboardVector_mem {n : ℕ} [NeZero n] {x : Fin n → ℚ}
    (hx : x - checkerboardVector n ∈ (checkerboardLattice n).carrier) :
    1 ≤ ∑ i : Fin n, x i * x i := by
  have hxdual : x ∈ (checkerboardLattice n).dualCarrier := by
    have h1 := (checkerboardLattice n).le_dual hx
    simpa using (checkerboardLattice n).dualCarrier.add_mem h1 checkerboardVector_mem_dualCarrier
  have hmk : (Submodule.Quotient.mk ⟨x, hxdual⟩ : (checkerboardLattice n).DiscriminantGroup) =
      checkerboardVectorClass n := by
    rw [mk_eq_checkerboardVectorClass_iff, ← checkerboardLattice_carrier]
    exact hx
  have hleast := (isLeast_form_self_checkerboardVectorClass (n := n)).2
    ⟨⟨x, hxdual⟩, hmk, rfl⟩
  rw [checkerboardLattice_form_apply] at hleast
  exact hleast

/-- Any vector in the `[V]` class of `D_2` has `leftSpacetimeWeight lam ≥ 1 / 2`. -/
theorem half_le_leftSpacetimeWeight_of_isD2Vector {lam : Fin 2 → ℚ} (h : IsD2Vector lam) :
    1 / 2 ≤ leftSpacetimeWeight lam := by
  rw [leftSpacetimeWeight_def]
  have h1 := one_le_sum_mul_self_of_sub_checkerboardVector_mem ((isD2Vector_def lam).mp h)
  linarith

/-- Any vector in the `[V]` class of `D_5` has `rightGaugeWeight 0 lamR ≥ 1 / 2`. -/
theorem half_le_rightGaugeWeight_of_isD5Vector {lamR : Fin 5 → ℚ} (h : IsD5Vector lamR) :
    1 / 2 ≤ rightGaugeWeight 0 lamR := by
  rw [rightGaugeWeight_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  have h1 := one_le_sum_mul_self_of_sub_checkerboardVector_mem ((isD5Vector_def lamR).mp h)
  linarith

/-- If `lamR ∈ [V]` of `D_5` satisfies `lamR^2 ≤ 2`, then necessarily `lamR^2 = 1` and
`lamR = ±e_α` for some coordinate `α : Fin 5`. -/
theorem sum_mul_self_eq_one_of_isD5Vector_le_two {lamR : Fin 5 → ℚ} (h : IsD5Vector lamR)
    (hle : ∑ α : Fin 5, lamR α * lamR α ≤ 2) :
    ∑ α : Fin 5, lamR α * lamR α = 1 ∧
      ∃ α : Fin 5, lamR = Pi.single α 1 ∨ lamR = -Pi.single α 1 := by
  obtain ⟨hint, m, hm⟩ := (mem_checkerboardLattice_carrier_iff _).mp ((isD5Vector_def lamR).mp h)
  have hcoord_int : ∀ α : Fin 5, ∃ z : ℤ, lamR α = z := fun α ↦ by
    obtain ⟨w, hw⟩ := hint α
    rw [Pi.sub_apply, checkerboardVector_apply] at hw
    split_ifs at hw
    · exact ⟨w + 1, by push_cast; linarith⟩
    · exact ⟨w, by linarith⟩
  choose z hz using hcoord_int
  have hsum_odd : Odd (∑ α : Fin 5, z α) := by
    have hq : ∑ α : Fin 5, ((z α : ℤ) : ℚ) = ((2 * m + 1 : ℤ) : ℚ) := by
      simp_rw [Pi.sub_apply] at hm
      have hsub : ∑ α : Fin 5, (lamR α - checkerboardVector 5 α) =
          (∑ α : Fin 5, lamR α) - ∑ α : Fin 5, checkerboardVector 5 α :=
        Finset.sum_sub_distrib _ _
      rw [hsub, sum_checkerboardVector] at hm
      push_cast
      have hlam : ∑ α : Fin 5, (z α : ℚ) = ∑ α : Fin 5, lamR α :=
        Finset.sum_congr rfl fun α _ ↦ (hz α).symm
      rw [hlam]
      linarith
    have hZ : ∑ α : Fin 5, z α = 2 * m + 1 := by exact_mod_cast hq
    exact ⟨m, by omega⟩
  have hdiff_even : ∀ s : Finset (Fin 5), Even (∑ α ∈ s, (z α * z α - z α)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (int_mul_self_sub_even (z a)).add ih
  have hsq_odd : Odd (∑ α : Fin 5, z α * z α) := by
    have hsplit : ∑ α : Fin 5, z α * z α =
        (∑ α : Fin 5, (z α * z α - z α)) + ∑ α : Fin 5, z α := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]
    exact (hdiff_even Finset.univ).add_odd hsum_odd
  have h1 := one_le_sum_mul_self_of_sub_checkerboardVector_mem ((isD5Vector_def lamR).mp h)
  have hcast : ∑ α : Fin 5, lamR α * lamR α = ((∑ α : Fin 5, z α * z α : ℤ) : ℚ) := by
    push_cast
    exact Finset.sum_congr rfl fun α _ ↦ by rw [hz α]
  rw [hcast] at h1 hle
  have hZ1 : 1 ≤ ∑ α : Fin 5, z α * z α := by exact_mod_cast h1
  have hZ2 : ∑ α : Fin 5, z α * z α ≤ 2 := by exact_mod_cast hle
  obtain ⟨k, hk⟩ := hsq_odd
  have hZeq : ∑ α : Fin 5, z α * z α = 1 := by omega
  have hnorm1 : ∑ α : Fin 5, lamR α * lamR α = 1 := by
    rw [hcast, hZeq]
    norm_num
  have hmem : lamR - checkerboardVector 5 ∈ checkerboardCarrier 5 := by
    rw [← checkerboardLattice_carrier]
    exact (isD5Vector_def lamR).mp h
  have hbasis := (sub_checkerboardVector_mem_and_form_self_eq_one_iff (n := 5) lamR).mp
    ⟨hmem, by rw [checkerboardLattice_form_apply]; exact hnorm1⟩
  exact ⟨hnorm1, hbasis⟩

/-- Any weight in `[S]` or `[C]` of `D_5` contributes at least `5 / 8` to `rightGaugeWeight`. -/
theorem five_eighths_le_rightGaugeWeight_of_isD5Spinor {lamR : Fin 5 → ℚ} (h : IsD5Spinor lamR) :
    5 / 8 ≤ rightGaugeWeight 0 lamR := by
  have hmem : lamR - checkerboardSpinor 5 ∈ checkerboardCarrier 5 := by
    rw [← checkerboardLattice_carrier]
    exact (isD5Spinor_def lamR).mp h
  have hge := div_four_le_checkerboardLattice_form_self_of_sub_checkerboardSpinor_mem hmem
  rw [checkerboardLattice_form_apply] at hge
  rw [rightGaugeWeight_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  norm_num at hge
  linarith

/-- Any weight in `[C]` of `D_5` contributes at least `5 / 8` to `rightGaugeWeight`. -/
theorem five_eighths_le_rightGaugeWeight_of_isD5Cospinor {lamR : Fin 5 → ℚ}
    (h : IsD5Cospinor lamR) : 5 / 8 ≤ rightGaugeWeight 0 lamR := by
  have hmem : lamR - checkerboardCospinor 5 ∈ checkerboardCarrier 5 := by
    rw [← checkerboardLattice_carrier]
    exact (isD5Cospinor_def lamR).mp h
  have hge := div_four_le_checkerboardLattice_form_self_of_sub_checkerboardCospinor_mem hmem
  rw [checkerboardLattice_form_apply] at hge
  rw [rightGaugeWeight_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  norm_num at hge
  linarith

private theorem sq_one_of_odd_sum_le_six {a : Fin 5 → ℤ}
    (hodd : ∀ α : Fin 5, ∃ t : ℤ, a α = 2 * t + 1)
    (hle : ∑ α : Fin 5, a α * a α ≤ 6) : ∀ α : Fin 5, a α = 1 ∨ a α = -1 := by
  have hge1 : ∀ α : Fin 5, 1 ≤ a α * a α := fun α ↦ by
    obtain ⟨t, ht⟩ := hodd α
    have hne : a α ≠ 0 := by omega
    linarith [mul_self_pos.mpr hne]
  intro α
  by_contra hne
  obtain ⟨t, ht⟩ := hodd α
  have hbad : t ≠ 0 ∧ t ≠ -1 := ⟨fun h ↦ hne (Or.inl (by omega)), fun h ↦ hne (Or.inr (by omega))⟩
  have ha9 : 9 ≤ a α * a α := by
    have : t ≥ 1 ∨ t ≤ -2 := by omega
    rcases this with h | h <;> rw [ht] <;> nlinarith
  have hsum_rest : 4 ≤ ∑ β ∈ Finset.univ.erase α, a β * a β := by
    have hcard : (Finset.univ.erase α : Finset (Fin 5)).card = 4 := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ α)]
    calc (4 : ℤ) = ∑ _ ∈ Finset.univ.erase α, (1 : ℤ) := by simp [hcard]
      _ ≤ ∑ β ∈ Finset.univ.erase α, a β * a β :=
          Finset.sum_le_sum fun β _ ↦ hge1 β
  have hsplit := Finset.add_sum_erase Finset.univ (fun β ↦ a β * a β) (Finset.mem_univ α)
  omega

/-- Any weight in `[S]` of `D_5` with `∑ α, lamR α ^ 2 ≤ 3 / 2` satisfies `IsD5SpinorSign` and
has `rightGaugeWeight 0 lamR = 5 / 8`. -/
theorem isD5SpinorSign_of_isD5Spinor_le_three_halves {lamR : Fin 5 → ℚ} (h : IsD5Spinor lamR)
    (hle : ∑ α : Fin 5, lamR α * lamR α ≤ 3 / 2) :
    IsD5SpinorSign lamR ∧ rightGaugeWeight 0 lamR = 5 / 8 := by
  obtain ⟨hint, m, hm⟩ := (mem_checkerboardLattice_carrier_iff _).mp ((isD5Spinor_def lamR).mp h)
  choose z hz using hint
  have hcoord : ∀ α : Fin 5, lamR α = (z α : ℚ) + 1 / 2 := fun α ↦ by
    have hα := hz α
    rw [Pi.sub_apply, checkerboardSpinor_apply] at hα
    linarith
  let a : Fin 5 → ℤ := fun α ↦ 2 * z α + 1
  have hsum_le : ∑ α : Fin 5, a α * a α ≤ 6 := by
    have hq : ((∑ α : Fin 5, a α * a α : ℤ) : ℚ) = 4 * ∑ α : Fin 5, lamR α * lamR α := by
      rw [Finset.mul_sum]
      push_cast [a]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hcoord α]; ring
    have hle4 : 4 * ∑ α : Fin 5, lamR α * lamR α ≤ 6 := by linarith
    rw [← hq] at hle4
    exact_mod_cast hle4
  have hpm := sq_one_of_odd_sum_le_six (fun α ↦ ⟨z α, rfl⟩) hsum_le
  have hvals : ∀ α : Fin 5, lamR α = 1 / 2 ∨ lamR α = -(1 / 2) := fun α ↦ by
    have ha := hpm α
    rw [hcoord α]
    rcases ha with ha | ha
    · left; have : z α = 0 := by omega
      rw [this]; norm_num
    · right; have : z α = -1 := by omega
      rw [this]; norm_num
  have hsum_z : ∑ α : Fin 5, (z α : ℚ) = 2 * m := by
    simpa [Pi.sub_apply, Finset.sum_sub_distrib, sum_checkerboardSpinor, hcoord] using hm
  have hsign : IsD5SpinorSign lamR := by
    rw [isD5SpinorSign_def]
    refine ⟨hvals, m + 1, ?_⟩
    have hsplit : ∑ α : Fin 5, lamR α = (∑ α : Fin 5, (z α : ℚ)) + 5 / 2 := by
      simp_rw [hcoord, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [hsplit, hsum_z]
    push_cast; ring
  have hsq : ∑ α : Fin 5, lamR α * lamR α = 5 / 4 := by
    have hterm : ∀ α : Fin 5, lamR α * lamR α = 1 / 4 := fun α ↦ by
      rcases hvals α with ha | ha <;> rw [ha] <;> norm_num
    simp [hterm]; norm_num
  refine ⟨hsign, ?_⟩
  rw [rightGaugeWeight_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hsq]
  norm_num

/-- Any weight in `[C]` of `D_5` with `∑ α, lamR α ^ 2 ≤ 3 / 2` satisfies `IsD5CospinorSign` and
has `rightGaugeWeight 0 lamR = 5 / 8`. -/
theorem isD5CospinorSign_of_isD5Cospinor_le_three_halves {lamR : Fin 5 → ℚ} (h : IsD5Cospinor lamR)
    (hle : ∑ α : Fin 5, lamR α * lamR α ≤ 3 / 2) :
    IsD5CospinorSign lamR ∧ rightGaugeWeight 0 lamR = 5 / 8 := by
  obtain ⟨hint, m, hm⟩ := (mem_checkerboardLattice_carrier_iff _).mp ((isD5Cospinor_def lamR).mp h)
  choose z hz using hint
  have hcoord : ∀ α : Fin 5, lamR α = (z α : ℚ) + checkerboardCospinor 5 α := fun α ↦ by
    have hα := hz α
    rw [Pi.sub_apply] at hα
    linarith
  let a : Fin 5 → ℤ := fun α ↦
    if α = ⊤ then 2 * z α - 1 else 2 * z α + 1
  have hodd : ∀ α : Fin 5, ∃ t : ℤ, a α = 2 * t + 1 := fun α ↦ by
    dsimp [a]
    split_ifs
    · exact ⟨z α - 1, by ring⟩
    · exact ⟨z α, rfl⟩
  have hsum_le : ∑ α : Fin 5, a α * a α ≤ 6 := by
    have hq : ((∑ α : Fin 5, a α * a α : ℤ) : ℚ) = 4 * ∑ α : Fin 5, lamR α * lamR α := by
      rw [Finset.mul_sum]
      push_cast [a]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hcoord α, checkerboardCospinor_apply]
      split_ifs <;> ring
    have hle4 : 4 * ∑ α : Fin 5, lamR α * lamR α ≤ 6 := by linarith
    rw [← hq] at hle4
    exact_mod_cast hle4
  have hpm := sq_one_of_odd_sum_le_six hodd hsum_le
  have hvals : ∀ α : Fin 5, lamR α = 1 / 2 ∨ lamR α = -(1 / 2) := fun α ↦ by
    have ha := hpm α
    dsimp only [a] at ha
    rw [hcoord α, checkerboardCospinor_apply]
    split_ifs at ha ⊢
    · rcases ha with h1 | h1
      · left; have : z α = 1 := by omega
        rw [this]; norm_num
      · right; have : z α = 0 := by omega
        rw [this]; norm_num
    · rcases ha with h1 | h1
      · left; have : z α = 0 := by omega
        rw [this]; norm_num
      · right; have : z α = -1 := by omega
        rw [this]; norm_num
  have hsum_z : ∑ α : Fin 5, (z α : ℚ) = 2 * m := by
    have hc : ∑ α : Fin 5, (lamR α - checkerboardCospinor 5 α) = 2 * m := by
      simpa [Pi.sub_apply] using hm
    have heq : ∑ α : Fin 5, (z α : ℚ) = ∑ α : Fin 5, (lamR α - checkerboardCospinor 5 α) :=
      Finset.sum_congr rfl fun α _ ↦ by rw [hcoord α]; ring
    rw [heq, hc]
  have hsign : IsD5CospinorSign lamR := by
    rw [isD5CospinorSign_def]
    refine ⟨hvals, m + 1, ?_⟩
    have hsplit : ∑ α : Fin 5, lamR α =
        (∑ α : Fin 5, (z α : ℚ)) + ∑ α : Fin 5, checkerboardCospinor 5 α := by
      simp_rw [hcoord, Finset.sum_add_distrib]
    rw [hsplit, hsum_z, sum_checkerboardCospinor]
    push_cast; norm_num; ring
  have hsq : ∑ α : Fin 5, lamR α * lamR α = 5 / 4 := by
    have hterm : ∀ α : Fin 5, lamR α * lamR α = 1 / 4 := fun α ↦ by
      rcases hvals α with ha | ha <;> rw [ha] <;> norm_num
    simp [hterm]; norm_num
  refine ⟨hsign, ?_⟩
  rw [rightGaugeWeight_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hsq]
  norm_num

end LatticeNormBounds

/-! ### 2. General Critical Left Massless Classification and Unitarity Bridge -/

section LeftMassless

private theorem eq_chiral_zero_of_weight_eq_zero {k : ℕ} {x : N2MinimalModelLabel k}
    (hs : x.s = 0) (hr : x.InFundamentalRange) (hw : x.weight = 0) :
    x = N2MinimalModelLabel.chiral k 0 (Nat.zero_le k) := by
  have hle := N2MinimalModelLabel.weight_ge_abs_charge_div_two hs hr
  rw [hw] at hle
  have hq0 : x.charge = 0 := by
    have : |x.charge| ≤ 0 := by linarith
    exact abs_nonpos_iff.mp this
  have hweq : x.weight = x.charge / 2 := by linarith
  have hch := (N2MinimalModelLabel.eq_chiral_iff_weight_eq_charge_div_two hs hr).mp hweq
  have hl0 : x.l = 0 := by
    have hq_int : x.q = 0 := by
      rw [N2MinimalModelLabel.charge_def, hs] at hq0
      simp only [Int.cast_zero, zero_div, sub_zero, div_eq_zero_iff, Int.cast_eq_zero] at hq0
      rcases hq0 with h0 | hden
      · exact h0
      · exfalso
        have hpos : (0 : ℚ) < ((k : ℤ) : ℚ) + 2 := by positivity
        linarith
    have hql := (N2MinimalModelLabel.weight_eq_charge_div_two_iff hs hr).mp hweq
    omega
  rw [hch]
  simp [hl0]

/-- Compact `N = 2` unitarity inequality `(7.UnitL)` in the NS sector: `|Q_L| / 2 ≤ Δ_{L,int}`. -/
theorem left_unitarity_bound (k : Fin 5 → ℕ) (q : ℚ) (lam : Fin 2 → ℚ)
    (x : ∀ i : Fin 5, N2MinimalModelLabel (k i)) (hs : ∀ i, (x i).s = 0)
    (hr : ∀ i, (x i).InFundamentalRange) :
    |(LeftVec.ofLabels k q lam x).leftQ k| / 2 ≤ ∑ i : Fin 5, (x i).weight := by
  rw [LeftVec.leftQ_ofLabels]
  exact sum_field_weight_ge_half_sum_charge x hs hr

/-- Bridge to unitary `N = 2` superconformal algebra representations (`LieSuperalgebra`):
for every nonzero NS primary `v` in a unitary representation, `|Q| / 2 ≤ Δ` with equality iff
`v` is chiral (`Δ = Q / 2`) or anti-chiral (`Δ = -Q / 2`). -/
theorem nsUnitaryRep_chiral_saturation {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] (rep : LieSuperalgebra.N2Superconformal.NSUnitaryRepresentation 𝕜 V)
    {v : V} {Δ Q : ℝ} (hv : v ≠ 0) (hp : rep.IsNSPrimary v Δ Q) :
    |Q| / 2 ≤ Δ ∧ (rep.IsChiralPrimary v Δ Q ↔ Δ = Q / 2) ∧
      (rep.IsAntiChiralPrimary v Δ Q ↔ Δ = -Q / 2) :=
  ⟨rep.abs_charge_div_two_le_weight_of_isNSPrimary hv hp,
   rep.isChiralPrimary_iff_weight_eq_half_charge hv hp,
   rep.isAntiChiralPrimary_iff_weight_eq_neg_half_charge hv hp⟩

/-- **Classification of massless NS left movers (`(7.ScalL)`, `(7.UnitL)`, `(3.Vect)`)**:
any massless (`Δ_L = 1`) NS (`q = -1`, `s_L = 0`) left-moving physical vertex obeying `N = 1`
consistency, `LeftGSO`, and fundamental-range unitarity is either:
1. a chiral massless scalar with `λ = 0`, `Q_L = 1`, `∑ l_i / (k_i + 2) = 1`;
2. an anti-chiral massless scalar with `λ = 0`, `Q_L = -1`, `∑ l_i / (k_i + 2) = 1`; or
3. a massless vector boson with `λ = ±e_a` (`D_2` vector) and `Q_L = 0`, `x_i = (0, 0, 0)`. -/
theorem left_massless_ns_classification {k : Fin 5 → ℕ} {lam : Fin 2 → ℚ}
    {x : ∀ i : Fin 5, N2MinimalModelLabel (k i)}
    (hn1 : SatisfiesLeftN1Consistency k (LeftVec.ofLabels k (-1) lam x))
    (hgso : LeftGSO k (LeftVec.ofLabels k (-1) lam x))
    (hs : ∀ i, (x i).s = 0) (hr : ∀ i, (x i).InFundamentalRange)
    (hlam : lam ∈ (checkerboardLattice 2).dualCarrier)
    (hmass : leftWeight (-1) lam (∑ i : Fin 5, (x i).weight) = 1) :
    (lam = 0 ∧ (LeftVec.ofLabels k (-1) lam x).leftQ k = 1 ∧
      (∀ i, x i = N2MinimalModelLabel.chiral (k i) (x i).l (x i).l_le) ∧
      (∑ i : Fin 5, ((x i).l : ℚ) / ((k i : ℚ) + 2) = 1) ∧
      LeftVec.ofLabels k (-1) lam x =
        leftChiralScalarVec k (fun i ↦ (x i).l) (fun i ↦ (x i).l_le)) ∨
    (lam = 0 ∧ (LeftVec.ofLabels k (-1) lam x).leftQ k = -1 ∧
      (∀ i, x i = N2MinimalModelLabel.antiChiral (k i) (x i).l (x i).l_le) ∧
      (∑ i : Fin 5, ((x i).l : ℚ) / ((k i : ℚ) + 2) = 1) ∧
      LeftVec.ofLabels k (-1) lam x =
        leftAntiChiralScalarVec k (fun i ↦ (x i).l) (fun i ↦ (x i).l_le)) ∨
    ((∃ a : Fin 2, lam = Pi.single a 1 ∨ lam = -Pi.single a 1) ∧
      (LeftVec.ofLabels k (-1) lam x).leftQ k = 0 ∧
      (∀ i, x i = N2MinimalModelLabel.chiral (k i) 0 (Nat.zero_le _))) := by
  let μL := LeftVec.ofLabels k (-1) lam x
  have hΔint_nonneg : 0 ≤ ∑ i : Fin 5, (x i).weight :=
    Finset.sum_nonneg fun i _ ↦ N2MinimalModelLabel.weight_nonneg_of_s_eq_zero (hs i) (hr i)
  have hbound := left_unitarity_bound k (-1) lam x hs hr
  rw [leftWeight_def, ghostPictureWeight_neg_one] at hmass
  have hlam' : μL.lam ∈ (checkerboardLattice 2).dualCarrier := by simpa [μL] using hlam
  rcases (ns_sector_d2_and_even_sL hn1 hlam' (LeftVec.ofLabels_q k (-1) lam x)).2 with h0 | hV
  · have h0_orig : IsD2Zero lam := by simpa [μL] using h0
    have hlam0 : lam = 0 := by
      by_contra hne
      have hge := two_le_sum_mul_self_of_mem_checkerboardCarrier ((isD2Zero_def lam).mp h0_orig) hne
      have hst : 1 ≤ leftSpacetimeWeight lam := by rw [leftSpacetimeWeight_def]; linarith
      linarith
    have hΔint : ∑ i : Fin 5, (x i).weight = 1 / 2 := by
      rw [hlam0, leftSpacetimeWeight_def] at hmass
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div, add_zero] at hmass
      linarith
    obtain ⟨z, hz⟩ :=
      (isD2Zero_iff_leftQ_of_leftGSO hlam' hn1 hgso (LeftVec.ofLabels_q k (-1) lam x)).mp h0
    have habs : |μL.leftQ k| ≤ 1 := by linarith
    have hz_bound : z = 0 ∨ z = -1 := by
      have hz1 : -1 ≤ (2 * z + 1 : ℚ) := by linarith [(abs_le.mp habs).1, hz]
      have hz2 : (2 * z + 1 : ℚ) ≤ 1 := by linarith [(abs_le.mp habs).2, hz]
      have hZ1 : -1 ≤ 2 * z + 1 := by exact_mod_cast hz1
      have hZ2 : 2 * z + 1 ≤ 1 := by exact_mod_cast hz2
      omega
    rcases hz_bound with rfl | rfl
    · have hQ : μL.leftQ k = 1 := by simpa using hz
      have hsat : ∑ i : Fin 5, (x i).weight = (∑ i : Fin 5, (x i).charge) / 2 := by
        have hq := hQ; dsimp [μL] at hq; rw [LeftVec.leftQ_ofLabels] at hq; linarith
      have hql := (sum_weight_eq_half_sum_charge_iff x hs hr).mp hsat
      have hx_ch : ∀ i, x i = N2MinimalModelLabel.chiral (k i) (x i).l (x i).l_le := fun i ↦ by
        ext <;> simp [hql i, hs i]
      have hsum_l : ∑ i : Fin 5, ((x i).l : ℚ) / ((k i : ℚ) + 2) = 1 := by
        have hq := hQ
        dsimp [μL] at hq
        rw [LeftVec.leftQ_ofLabels] at hq
        have hch : ∀ i, (x i).charge = ((x i).l : ℚ) / ((k i : ℚ) + 2) := fun i ↦ by
          rw [hx_ch i, N2MinimalModelLabel.charge_chiral, N2MinimalModelLabel.chiral_l]
        simp_rw [hch] at hq
        exact hq
      have hμ : μL = leftChiralScalarVec k (fun i ↦ (x i).l) (fun i ↦ (x i).l_le) :=
        LeftVec.ext (by simp [μL]) (by simp [μL, hlam0])
          (funext fun i ↦ by simp [μL, hql i]) (funext fun i ↦ by simp [μL, hs i])
      exact Or.inl ⟨hlam0, hQ, hx_ch, hsum_l, hμ⟩
    · have hQ : μL.leftQ k = -1 := by norm_num at hz; exact hz
      have hsat : ∑ i : Fin 5, (x i).weight = -(∑ i : Fin 5, (x i).charge) / 2 := by
        have hq := hQ; dsimp [μL] at hq; rw [LeftVec.leftQ_ofLabels] at hq; linarith
      have hql := (sum_weight_eq_neg_half_sum_charge_iff x hs hr).mp hsat
      have hx_ach : ∀ i, x i = N2MinimalModelLabel.antiChiral (k i) (x i).l (x i).l_le :=
        fun i ↦ by ext <;> simp [hql i, hs i]
      have hsum_l : ∑ i : Fin 5, ((x i).l : ℚ) / ((k i : ℚ) + 2) = 1 := by
        have hq := hQ
        dsimp [μL] at hq
        rw [LeftVec.leftQ_ofLabels] at hq
        have hach : ∀ i, (x i).charge = -((x i).l : ℚ) / ((k i : ℚ) + 2) := fun i ↦ by
          rw [hx_ach i, N2MinimalModelLabel.charge_antiChiral, N2MinimalModelLabel.antiChiral_l]
        simp_rw [hach, neg_div, Finset.sum_neg_distrib] at hq
        linarith
      have hμ : μL = leftAntiChiralScalarVec k (fun i ↦ (x i).l) (fun i ↦ (x i).l_le) :=
        LeftVec.ext (by simp [μL]) (by simp [μL, hlam0])
          (funext fun i ↦ by simp [μL, hql i]) (funext fun i ↦ by simp [μL, hs i])
      exact Or.inr (Or.inl ⟨hlam0, hQ, hx_ach, hsum_l, hμ⟩)
  · rw [LeftVec.ofLabels_lam] at hV
    have hst_ge := half_le_leftSpacetimeWeight_of_isD2Vector hV
    have hst_eq : leftSpacetimeWeight lam = 1 / 2 := by linarith
    have hΔint : ∑ i : Fin 5, (x i).weight = 0 := by linarith
    have hform1 : (checkerboardLattice 2).form lam lam = 1 := by
      rw [checkerboardLattice_form_apply]
      rw [leftSpacetimeWeight_def] at hst_eq
      linarith
    have hmem2 : lam - checkerboardVector 2 ∈ checkerboardCarrier 2 := by
      rw [← checkerboardLattice_carrier]
      exact (isD2Vector_def lam).mp hV
    have hbasis := (sub_checkerboardVector_mem_and_form_self_eq_one_iff (n := 2) lam).mp
      ⟨hmem2, hform1⟩
    have hQ : μL.leftQ k = 0 := by
      have : |μL.leftQ k| ≤ 0 := by linarith
      exact abs_nonpos_iff.mp this
    have hx0 : ∀ i, x i = N2MinimalModelLabel.chiral (k i) 0 (Nat.zero_le _) := by
      have hwi : ∀ i ∈ Finset.univ, (x i).weight = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          N2MinimalModelLabel.weight_nonneg_of_s_eq_zero (hs i) (hr i)).mp hΔint
      exact fun i ↦ eq_chiral_zero_of_weight_eq_zero (hs i) (hr i) (hwi i (Finset.mem_univ i))
    exact Or.inr (Or.inr ⟨hbasis, hQ, hx0⟩)

end LeftMassless

/-! ### 3. General Critical Right Matter Classification and `E_6` Weights -/

section RightMassless

/-- Compact `N = 2` unitarity inequality `(7.UnitR)` in the NS sector: `|Q_R| / 2 ≤ Δ_{R,int}`. -/
theorem right_unitarity_bound (k : Fin 5 → ℕ) (eta : Fin 8 → ℚ) (lamR : Fin 5 → ℚ)
    (xR : ∀ i : Fin 5, N2MinimalModelLabel (k i)) (hs : ∀ i, (xR i).s = 0)
    (hr : ∀ i, (xR i).InFundamentalRange) :
    |(RightVec.ofLabels k eta lamR xR).rightQ k| / 2 ≤ ∑ i : Fin 5, (xR i).weight := by
  rw [RightVec.rightQ_ofLabels]
  exact sum_field_weight_ge_half_sum_charge xR hs hr

/-- The `27` highest weight `(0, 2/√3)` corresponds to `((0 : Fin 5 → ℚ), 2/6)` in
`typeE₆GluedLattice.dualCarrier` with squared norm `4/3`. -/
theorem e6Weight_of_27_highestWeight :
    ((0 : Fin 5 → ℚ), (2 / 6 : ℚ)) ∈ typeE₆GluedLattice.dualCarrier ∧
      typeE₆GluedLattice.norm ((0 : Fin 5 → ℚ), (2 / 6 : ℚ)) = 4 / 3 ∧
      e6GluedRealEmbed ((0 : Fin 5 → ℚ), (2 / 6 : ℚ)) =
        fun m ↦ if m = 5 then 2 / Real.sqrt 3 else 0 := by
  have hEq : ((2 / 6 : ℚ)) = 1 / 3 := by norm_num
  refine ⟨?_, ?_, funext fun m ↦ ?_⟩
  · rw [hEq]; exact zero_one_third_mem_typeE₆GluedLattice_dualCarrier
  · rw [hEq]; exact norm_typeE₆GluedLattice_zero_one_third
  · fin_cases m
    · change e6GluedRealEmbed ((0 : Fin 5 → ℚ), (2 / 6 : ℚ)) (0 : Fin 5).castSucc = _
      rw [e6GluedRealEmbed_castSucc]; simp
    · change e6GluedRealEmbed ((0 : Fin 5 → ℚ), (2 / 6 : ℚ)) (1 : Fin 5).castSucc = _
      rw [e6GluedRealEmbed_castSucc]; simp
    · change e6GluedRealEmbed ((0 : Fin 5 → ℚ), (2 / 6 : ℚ)) (2 : Fin 5).castSucc = _
      rw [e6GluedRealEmbed_castSucc]; simp
    · change e6GluedRealEmbed ((0 : Fin 5 → ℚ), (2 / 6 : ℚ)) (3 : Fin 5).castSucc = _
      rw [e6GluedRealEmbed_castSucc]; simp
    · change e6GluedRealEmbed ((0 : Fin 5 → ℚ), (2 / 6 : ℚ)) (4 : Fin 5).castSucc = _
      rw [e6GluedRealEmbed_castSucc]; simp
    · change e6GluedRealEmbed ((0 : Fin 5 → ℚ), (2 : ℚ) / 6) 5 = _
      rw [e6GluedRealEmbed_five_div_six]; simp

/-- The `\bar{27}` weight `e₁ + (1/√3) e₆` corresponds to `(Pi.single 0 1, 1/6)` in
`typeE₆GluedLattice.dualCarrier` with squared norm `4/3`. -/
theorem e6Weight_of_27bar_highestWeight :
    (Pi.single 0 (1 : ℚ), (1 / 6 : ℚ)) ∈ typeE₆GluedLattice.dualCarrier ∧
      typeE₆GluedLattice.norm (Pi.single 0 (1 : ℚ), (1 / 6 : ℚ)) = 4 / 3 ∧
      e6GluedRealEmbed (Pi.single 0 (1 : ℚ), (1 / 6 : ℚ)) =
        fun m ↦ if m = 0 then 1 else if m = 5 then 1 / Real.sqrt 3 else 0 := by
  have hlast : (⊤ : Fin 5) = 4 := rfl
  refine ⟨?_, ?_, funext fun m ↦ ?_⟩
  · rw [mem_typeE₆GluedLattice_dualCarrier_iff]
    refine ⟨?_, (mem_rankOne_dualCarrier_iff (a := 12) (1 / 6 : ℚ)).mpr ⟨2, by norm_num⟩, ⟨1, ?_⟩⟩
    · rw [mem_checkerboardLattice_dualCarrier_iff]
      refine ⟨fun α ↦ ?_, ⟨0, by simp [hlast]⟩⟩
      fin_cases α <;>
        [exact ⟨1, by simp [hlast]⟩; exact ⟨0, by simp [hlast]⟩;
         exact ⟨0, by simp [hlast]⟩; exact ⟨0, by simp [hlast]⟩;
         exact ⟨0, by simp [hlast]⟩]
    · rw [checkerboardLattice_form_checkerboardSpinor]
      simp only [Fin.sum_univ_five, Pi.single_apply]
      norm_num
  · rw [norm_apply, typeE₆GluedLattice_form_apply]
    simp only [Fin.sum_univ_five, Pi.single_apply]
    norm_num
  · fin_cases m
    · change e6GluedRealEmbed (Pi.single 0 (1 : ℚ), (1 / 6 : ℚ)) (0 : Fin 5).castSucc = _
      rw [e6GluedRealEmbed_castSucc]; simp
    · change e6GluedRealEmbed (Pi.single 0 (1 : ℚ), (1 / 6 : ℚ)) (1 : Fin 5).castSucc = _
      rw [e6GluedRealEmbed_castSucc]; simp
    · change e6GluedRealEmbed (Pi.single 0 (1 : ℚ), (1 / 6 : ℚ)) (2 : Fin 5).castSucc = _
      rw [e6GluedRealEmbed_castSucc]; simp
    · change e6GluedRealEmbed (Pi.single 0 (1 : ℚ), (1 / 6 : ℚ)) (3 : Fin 5).castSucc = _
      rw [e6GluedRealEmbed_castSucc]; simp
    · change e6GluedRealEmbed (Pi.single 0 (1 : ℚ), (1 / 6 : ℚ)) (4 : Fin 5).castSucc = _
      rw [e6GluedRealEmbed_castSucc]; simp
    · change e6GluedRealEmbed (Pi.single 0 (1 : ℚ), (1 : ℚ) / 6) 5 = _
      rw [e6GluedRealEmbed_five_div_six]; simp

/-- Every cospinor weight `ωd` with `IsD5CospinorSign ωd` (`Q_R = 1 / 2`) defines a `27` weight
`(ωd, 1 / 12) ∈ typeE₆GluedLattice.dualCarrier` of squared norm `4 / 3`. -/
theorem e6Weight_of_27_spinor {ωd : Fin 5 → ℚ} (h : IsD5CospinorSign ωd) :
    (ωd, (1 / 12 : ℚ)) ∈ typeE₆GluedLattice.dualCarrier ∧
      typeE₆GluedLattice.norm (ωd, (1 / 12 : ℚ)) = 4 / 3 := by
  have hcos : IsD5Cospinor ωd := isD5Cospinor_of_isD5CospinorSign h
  obtain ⟨hvals, m, hm⟩ := (isD5CospinorSign_def ωd).mp h
  refine ⟨?_, ?_⟩
  · rw [mem_typeE₆GluedLattice_dualCarrier_iff]
    refine ⟨isD5Cospinor_mem_dual hcos, (mem_rankOne_dualCarrier_iff 12 _).mpr ⟨1, by norm_num⟩,
      m, ?_⟩
    rw [checkerboardLattice_form_checkerboardSpinor, hm]
    push_cast; norm_num; ring
  · rw [norm_apply, typeE₆GluedLattice_form_apply]
    have hsq : ∑ α : Fin 5, ωd α * ωd α = 5 / 4 := by
      have hterm : ∀ α : Fin 5, ωd α * ωd α = 1 / 4 := fun α ↦ by
        rcases hvals α with ha | ha <;> rw [ha] <;> norm_num
      simp [hterm]; norm_num
    rw [hsq]; norm_num

/-- Every spinor weight `ω` with `IsD5SpinorSign ω` (`Q_R = -1 / 2`) defines a `\bar{27}` weight
`(ω, -1 / 12) ∈ typeE₆GluedLattice.dualCarrier` of squared norm `4 / 3`. -/
theorem e6Weight_of_27bar_spinor {ω : Fin 5 → ℚ} (h : IsD5SpinorSign ω) :
    (ω, -(1 / 12 : ℚ)) ∈ typeE₆GluedLattice.dualCarrier ∧
      typeE₆GluedLattice.norm (ω, -(1 / 12 : ℚ)) = 4 / 3 := by
  have hsp : IsD5Spinor ω := isD5Spinor_of_isD5SpinorSign h
  obtain ⟨hvals, m, hm⟩ := (isD5SpinorSign_def ω).mp h
  refine ⟨?_, ?_⟩
  · rw [mem_typeE₆GluedLattice_dualCarrier_iff]
    refine ⟨isD5Spinor_mem_dual hsp, (mem_rankOne_dualCarrier_iff 12 _).mpr ⟨-1, by norm_num⟩,
      m, ?_⟩
    rw [checkerboardLattice_form_checkerboardSpinor, hm]
    push_cast; norm_num; ring
  · rw [norm_apply, typeE₆GluedLattice_form_apply]
    have hsq : ∑ α : Fin 5, ω α * ω α = 5 / 4 := by
      have hterm : ∀ α : Fin 5, ω α * ω α = 1 / 4 := fun α ↦ by
        rcases hvals α with ha | ha <;> rw [ha] <;> norm_num
      simp [hterm]; norm_num
    rw [hsq]; norm_num

/-- **Classification of massless NS `E_8`-singlet right movers (`(7.UnitR)`, `(8.27)`,
`(8.27bar)`, `(7.Sing1)`, `(7.Sing2)`)**: any massless (`Δ_R = 1`) NS (`s_R = 0`) right-moving
vertex with `η = 0`, gauge consistency, right `"GSO"`, and fundamental-range unitarity is one of:
1. `Λ = 0`, `Q_R = 2`, chiral primary (`27` highest weight `(0, 2/√3)`), `Δ_{R,int} = 1`;
2. `Λ = 0`, `Q_R = -2`, anti-chiral primary (`\bar{27}` conjugate), `Δ_{R,int} = 1`;
3. `Λ = 0`, `Q_R = 0`, `Δ_{R,int} = 1` (`E_8 × E_6` singlet);
4. `Λ = ±e_α` (`D_5` vector), `Q_R = 1`, chiral primary (`\bar{27}` weight `(±e_α, 1/√3)` with
   sharp `Δ_{R,int} = 1 / 2`);
5. `Λ = ±e_α`, `Q_R = -1`, anti-chiral primary (`27` `10` partner, `Δ_{R,int} = 1 / 2`);
6. `IsD5SpinorSign Λ` (`D_5` spinor), `Q_R = -1 / 2`, `Δ_{R,int} = 3 / 8` (`\bar{27}` `16`
   partner);
7. `IsD5CospinorSign Λ` (`D_5` cospinor), `Q_R = 1 / 2`, `Δ_{R,int} = 3 / 8` (`27` `16` partner);
or
8. `Λ ∈ D_5` root (`Λ^2 = 2`), `Q_R = 0`, `x_{R,i} = (0, 0, 0)` (`SO(10)` gauge bosons). -/
theorem right_massless_ns_classification {k : Fin 5 → ℕ} {lamR : Fin 5 → ℚ}
    {xR : ∀ i : Fin 5, N2MinimalModelLabel (k i)}
    (hrg : SatisfiesRightGaugeConsistency (RightVec.ofLabels k 0 lamR xR))
    (hgso : RightGSO k (RightVec.ofLabels k 0 lamR xR))
    (hs : ∀ i, (xR i).s = 0) (hr : ∀ i, (xR i).InFundamentalRange)
    (hmass : rightWeight 0 lamR (∑ i : Fin 5, (xR i).weight) = 1) :
    (lamR = 0 ∧ (RightVec.ofLabels k 0 lamR xR).rightQ k = 2 ∧
      (∀ i, xR i = N2MinimalModelLabel.chiral (k i) (xR i).l (xR i).l_le) ∧
      (∑ i : Fin 5, ((xR i).l : ℚ) / ((k i : ℚ) + 2) = 2)) ∨
    (lamR = 0 ∧ (RightVec.ofLabels k 0 lamR xR).rightQ k = -2 ∧
      (∀ i, xR i = N2MinimalModelLabel.antiChiral (k i) (xR i).l (xR i).l_le) ∧
      (∑ i : Fin 5, ((xR i).l : ℚ) / ((k i : ℚ) + 2) = 2)) ∨
    (lamR = 0 ∧ (RightVec.ofLabels k 0 lamR xR).rightQ k = 0 ∧
      ∑ i : Fin 5, (xR i).weight = 1) ∨
    ((∃ α : Fin 5, lamR = Pi.single α 1 ∨ lamR = -Pi.single α 1) ∧
      (RightVec.ofLabels k 0 lamR xR).rightQ k = 1 ∧
      (∀ i, xR i = N2MinimalModelLabel.chiral (k i) (xR i).l (xR i).l_le) ∧
      (∑ i : Fin 5, ((xR i).l : ℚ) / ((k i : ℚ) + 2) = 1) ∧
      ∑ i : Fin 5, (xR i).weight = 1 / 2) ∨
    ((∃ α : Fin 5, lamR = Pi.single α 1 ∨ lamR = -Pi.single α 1) ∧
      (RightVec.ofLabels k 0 lamR xR).rightQ k = -1 ∧
      (∀ i, xR i = N2MinimalModelLabel.antiChiral (k i) (xR i).l (xR i).l_le) ∧
      (∑ i : Fin 5, ((xR i).l : ℚ) / ((k i : ℚ) + 2) = 1) ∧
      ∑ i : Fin 5, (xR i).weight = 1 / 2) ∨
    (IsD5SpinorSign lamR ∧ (RightVec.ofLabels k 0 lamR xR).rightQ k = -(1 / 2) ∧
      ∑ i : Fin 5, (xR i).weight = 3 / 8) ∨
    (IsD5CospinorSign lamR ∧ (RightVec.ofLabels k 0 lamR xR).rightQ k = 1 / 2 ∧
      ∑ i : Fin 5, (xR i).weight = 3 / 8) ∨
    (IsD5Zero lamR ∧ (∑ α : Fin 5, lamR α * lamR α = 2) ∧
      (RightVec.ofLabels k 0 lamR xR).rightQ k = 0 ∧
      (∀ i, xR i = N2MinimalModelLabel.chiral (k i) 0 (Nat.zero_le _))) := by
  let μR := RightVec.ofLabels k 0 lamR xR
  have hlamR : lamR ∈ (checkerboardLattice 5).dualCarrier := by
    simpa [μR] using ((satisfiesRightGaugeConsistency_def μR).mp hrg).2
  have hlamR' : μR.lamR ∈ (checkerboardLattice 5).dualCarrier := by simpa [μR] using hlamR
  have hΔint_nonneg : 0 ≤ ∑ i : Fin 5, (xR i).weight :=
    Finset.sum_nonneg fun i _ ↦ N2MinimalModelLabel.weight_nonneg_of_s_eq_zero (hs i) (hr i)
  have hbound := right_unitarity_bound k 0 lamR xR hs hr
  rw [rightWeight_def] at hmass
  have hgw_le : rightGaugeWeight 0 lamR ≤ 1 := by linarith
  rcases d5_dual_partition hlamR with h0 | hV | hS | hC
  · rcases eq_or_ne lamR 0 with rfl | hne
    · have hΔint : ∑ i : Fin 5, (xR i).weight = 1 := by
        rw [rightGaugeWeight_def] at hmass
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div, zero_add] at hmass
        exact hmass
      have h0' : IsD5Zero μR.lamR := by simpa [μR] using h0
      obtain ⟨z, hz⟩ := (isD5Zero_iff_rightQ_of_rightGSO hlamR' hgso).mp h0'
      have habs : |μR.rightQ k| ≤ 2 := by linarith
      have hz_cases : z = 1 ∨ z = 0 ∨ z = -1 := by
        have h1 : -2 ≤ (2 * z : ℚ) := by linarith [(abs_le.mp habs).1, hz]
        have h2 : (2 * z : ℚ) ≤ 2 := by linarith [(abs_le.mp habs).2, hz]
        have hZ1 : -2 ≤ 2 * z := by exact_mod_cast h1
        have hZ2 : 2 * z ≤ 2 := by exact_mod_cast h2
        omega
      rcases hz_cases with rfl | rfl | rfl
      · have hQ : μR.rightQ k = 2 := by simpa using hz
        have hsat : ∑ i : Fin 5, (xR i).weight = (∑ i : Fin 5, (xR i).charge) / 2 := by
          have hq := hQ; dsimp [μR] at hq; rw [RightVec.rightQ_ofLabels] at hq; linarith
        have hql := (sum_weight_eq_half_sum_charge_iff xR hs hr).mp hsat
        have hx_ch : ∀ i, xR i = N2MinimalModelLabel.chiral (k i) (xR i).l (xR i).l_le :=
          fun i ↦ by ext <;> simp [hql i, hs i]
        have hsum_l : ∑ i : Fin 5, ((xR i).l : ℚ) / ((k i : ℚ) + 2) = 2 := by
          have hq := hQ; dsimp [μR] at hq; rw [RightVec.rightQ_ofLabels] at hq
          have hch : ∀ i, (xR i).charge = ((xR i).l : ℚ) / ((k i : ℚ) + 2) := fun i ↦ by
            rw [hx_ch i, N2MinimalModelLabel.charge_chiral, N2MinimalModelLabel.chiral_l]
          simp_rw [hch] at hq
          exact hq
        exact Or.inl ⟨rfl, hQ, hx_ch, hsum_l⟩
      · have hQ : μR.rightQ k = 0 := by simpa using hz
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hQ, hΔint⟩))
      · have hQ : μR.rightQ k = -2 := by simpa using hz
        have hsat : ∑ i : Fin 5, (xR i).weight = -(∑ i : Fin 5, (xR i).charge) / 2 := by
          have hq := hQ; dsimp [μR] at hq; rw [RightVec.rightQ_ofLabels] at hq; linarith
        have hql := (sum_weight_eq_neg_half_sum_charge_iff xR hs hr).mp hsat
        have hx_ach : ∀ i, xR i = N2MinimalModelLabel.antiChiral (k i) (xR i).l (xR i).l_le :=
          fun i ↦ by ext <;> simp [hql i, hs i]
        have hsum_l : ∑ i : Fin 5, ((xR i).l : ℚ) / ((k i : ℚ) + 2) = 2 := by
          have hq := hQ; dsimp [μR] at hq; rw [RightVec.rightQ_ofLabels] at hq
          have hach : ∀ i, (xR i).charge = -((xR i).l : ℚ) / ((k i : ℚ) + 2) := fun i ↦ by
            rw [hx_ach i, N2MinimalModelLabel.charge_antiChiral, N2MinimalModelLabel.antiChiral_l]
          simp_rw [hach, neg_div, Finset.sum_neg_distrib] at hq
          linarith
        exact Or.inr (Or.inl ⟨rfl, hQ, hx_ach, hsum_l⟩)
    · have hge2 := two_le_sum_mul_self_of_mem_checkerboardCarrier ((isD5Zero_def lamR).mp h0) hne
      rw [rightGaugeWeight_def] at hmass hgw_le
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hmass hgw_le
      have hsq2 : ∑ α : Fin 5, lamR α * lamR α = 2 := by linarith
      have hΔint : ∑ i : Fin 5, (xR i).weight = 0 := by linarith
      have hQ : μR.rightQ k = 0 := by
        have : |μR.rightQ k| ≤ 0 := by linarith
        exact abs_nonpos_iff.mp this
      have hx0 : ∀ i, xR i = N2MinimalModelLabel.chiral (k i) 0 (Nat.zero_le _) := by
        have hwi : ∀ i ∈ Finset.univ, (xR i).weight = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
            N2MinimalModelLabel.weight_nonneg_of_s_eq_zero (hs i) (hr i)).mp hΔint
        exact fun i ↦ eq_chiral_zero_of_weight_eq_zero (hs i) (hr i) (hwi i (Finset.mem_univ i))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, hsq2, hQ, hx0⟩))))))
  · rw [rightGaugeWeight_def] at hgw_le
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hgw_le
    obtain ⟨hsq1, hbasis⟩ := sum_mul_self_eq_one_of_isD5Vector_le_two hV (by linarith)
    have hΔint : ∑ i : Fin 5, (xR i).weight = 1 / 2 := by
      rw [rightGaugeWeight_def] at hmass
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hsq1] at hmass
      linarith
    have hV' : IsD5Vector μR.lamR := by simpa [μR] using hV
    obtain ⟨z, hz⟩ := (isD5Vector_iff_rightQ_of_rightGSO hlamR' hgso).mp hV'
    have habs : |μR.rightQ k| ≤ 1 := by linarith
    have hz_cases : z = 0 ∨ z = -1 := by
      have h1 : -1 ≤ (2 * z + 1 : ℚ) := by linarith [(abs_le.mp habs).1, hz]
      have h2 : (2 * z + 1 : ℚ) ≤ 1 := by linarith [(abs_le.mp habs).2, hz]
      have hZ1 : -1 ≤ 2 * z + 1 := by exact_mod_cast h1
      have hZ2 : 2 * z + 1 ≤ 1 := by exact_mod_cast h2
      omega
    rcases hz_cases with rfl | rfl
    · have hQ : μR.rightQ k = 1 := by simpa using hz
      have hsat : ∑ i : Fin 5, (xR i).weight = (∑ i : Fin 5, (xR i).charge) / 2 := by
        have hq := hQ; dsimp [μR] at hq; rw [RightVec.rightQ_ofLabels] at hq; linarith
      have hql := (sum_weight_eq_half_sum_charge_iff xR hs hr).mp hsat
      have hx_ch : ∀ i, xR i = N2MinimalModelLabel.chiral (k i) (xR i).l (xR i).l_le :=
        fun i ↦ by ext <;> simp [hql i, hs i]
      have hsum_l : ∑ i : Fin 5, ((xR i).l : ℚ) / ((k i : ℚ) + 2) = 1 := by
        have hq := hQ; dsimp [μR] at hq; rw [RightVec.rightQ_ofLabels] at hq
        have hch : ∀ i, (xR i).charge = ((xR i).l : ℚ) / ((k i : ℚ) + 2) := fun i ↦ by
          rw [hx_ch i, N2MinimalModelLabel.charge_chiral, N2MinimalModelLabel.chiral_l]
        simp_rw [hch] at hq
        exact hq
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbasis, hQ, hx_ch, hsum_l, hΔint⟩)))
    · have hQ : μR.rightQ k = -1 := by norm_num at hz; exact hz
      have hsat : ∑ i : Fin 5, (xR i).weight = -(∑ i : Fin 5, (xR i).charge) / 2 := by
        have hq := hQ; dsimp [μR] at hq; rw [RightVec.rightQ_ofLabels] at hq; linarith
      have hql := (sum_weight_eq_neg_half_sum_charge_iff xR hs hr).mp hsat
      have hx_ach : ∀ i, xR i = N2MinimalModelLabel.antiChiral (k i) (xR i).l (xR i).l_le :=
        fun i ↦ by ext <;> simp [hql i, hs i]
      have hsum_l : ∑ i : Fin 5, ((xR i).l : ℚ) / ((k i : ℚ) + 2) = 1 := by
        have hq := hQ; dsimp [μR] at hq; rw [RightVec.rightQ_ofLabels] at hq
        have hach : ∀ i, (xR i).charge = -((xR i).l : ℚ) / ((k i : ℚ) + 2) := fun i ↦ by
          rw [hx_ach i, N2MinimalModelLabel.charge_antiChiral, N2MinimalModelLabel.antiChiral_l]
        simp_rw [hach, neg_div, Finset.sum_neg_distrib] at hq
        linarith
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbasis, hQ, hx_ach, hsum_l, hΔint⟩))))
  · have hgw := five_eighths_le_rightGaugeWeight_of_isD5Spinor hS
    have hΔint : ∑ i : Fin 5, (xR i).weight ≤ 3 / 8 := by linarith
    have hS' : IsD5Spinor μR.lamR := by simpa [μR] using hS
    obtain ⟨z, hz⟩ := (isD5Spinor_iff_rightQ_of_rightGSO hlamR' hgso).mp hS'
    have hq_abs : |μR.rightQ k| ≤ 3 / 4 := by linarith
    have hz1 : -(3 / 4 : ℚ) ≤ 2 * z - 1 / 2 := by linarith [(abs_le.mp hq_abs).1, hz]
    have hz2 : (2 * z - 1 / 2 : ℚ) ≤ 3 / 4 := by linarith [(abs_le.mp hq_abs).2, hz]
    have hZ1 : -1 ≤ 8 * z := by
      have : (-1 : ℚ) ≤ 8 * (z : ℚ) := by linarith
      exact_mod_cast this
    have hZ2 : 8 * z ≤ 5 := by
      have : 8 * (z : ℚ) ≤ 5 := by linarith
      exact_mod_cast this
    have hz0 : z = 0 := by omega
    have hQ : μR.rightQ k = -(1 / 2) := by rw [hz, hz0]; norm_num
    have hΔ_ge : 1 / 4 ≤ ∑ i : Fin 5, (xR i).weight := by
      have hab : |μR.rightQ k| = 1 / 2 := by rw [hQ]; norm_num
      linarith
    have hlam_le : ∑ α : Fin 5, lamR α * lamR α ≤ 3 / 2 := by
      rw [rightGaugeWeight_def] at hmass
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hmass
      linarith
    obtain ⟨hsign, hgw_eq⟩ := isD5SpinorSign_of_isD5Spinor_le_three_halves hS hlam_le
    have hΔ_eq : ∑ i : Fin 5, (xR i).weight = 3 / 8 := by linarith
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsign, hQ, hΔ_eq⟩)))))
  · have hgw := five_eighths_le_rightGaugeWeight_of_isD5Cospinor hC
    have hΔint : ∑ i : Fin 5, (xR i).weight ≤ 3 / 8 := by linarith
    have hC' : IsD5Cospinor μR.lamR := by simpa [μR] using hC
    obtain ⟨z, hz⟩ := (isD5Cospinor_iff_rightQ_of_rightGSO hlamR' hgso).mp hC'
    have hq_abs : |μR.rightQ k| ≤ 3 / 4 := by linarith
    have hz1 : -(3 / 4 : ℚ) ≤ 2 * z + 1 / 2 := by linarith [(abs_le.mp hq_abs).1, hz]
    have hz2 : (2 * z + 1 / 2 : ℚ) ≤ 3 / 4 := by linarith [(abs_le.mp hq_abs).2, hz]
    have hZ1 : -5 ≤ 8 * z := by
      have : (-5 : ℚ) ≤ 8 * (z : ℚ) := by linarith
      exact_mod_cast this
    have hZ2 : 8 * z ≤ 1 := by
      have : 8 * (z : ℚ) ≤ 1 := by linarith
      exact_mod_cast this
    have hz0 : z = 0 := by omega
    have hQ : μR.rightQ k = 1 / 2 := by rw [hz, hz0]; norm_num
    have hΔ_ge : 1 / 4 ≤ ∑ i : Fin 5, (xR i).weight := by
      have hab : |μR.rightQ k| = 1 / 2 := by rw [hQ]; norm_num
      linarith
    have hlam_le : ∑ α : Fin 5, lamR α * lamR α ≤ 3 / 2 := by
      rw [rightGaugeWeight_def] at hmass
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hmass
      linarith
    obtain ⟨hsign, hgw_eq⟩ := isD5CospinorSign_of_isD5Cospinor_le_three_halves hC hlam_le
    have hΔ_eq : ∑ i : Fin 5, (xR i).weight = 3 / 8 := by linarith
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hsign, hQ, hΔ_eq⟩))))))

private theorem quintic_ns_sum_weight_ne_three_eighths
    {xR : ∀ i : Fin 5, N2MinimalModelLabel (quinticLevels i)} (hs : ∀ i, (xR i).s = 0) :
    ∑ i : Fin 5, (xR i).weight ≠ 3 / 8 := by
  intro hsum
  let z : ℤ := ∑ i : Fin 5, (((xR i).l : ℤ) * ((xR i).l + 2) - (xR i).q ^ 2)
  have hz : (z : ℚ) = 20 * ∑ i : Fin 5, (xR i).weight := by
    rw [Finset.mul_sum]
    push_cast [z]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [N2MinimalModelLabel.weight_def, hs j]
    rw [show ((quinticLevels j : ℕ) : ℚ) = 3 by rw [quinticLevels_apply]; norm_num]
    push_cast; norm_num; ring
  have h15 : 2 * z = 15 := by
    have : ((2 * z : ℤ) : ℚ) = 15 := by push_cast; rw [hz, hsum]; norm_num
    exact_mod_cast this
  omega

/-- **Quintic specialization of `right_massless_ns_classification`**: on `quinticLevels`, NS
(`s_R = 0`) right-moving massless states cannot realize `Δ_{R,int} = 3 / 8`, so only the `1`,
`10`, singlet, and `SO(10)`-adjoint classes survive. -/
theorem right_massless_ns_classification_quintic {lamR : Fin 5 → ℚ}
    {xR : ∀ i : Fin 5, N2MinimalModelLabel (quinticLevels i)}
    (hrg : SatisfiesRightGaugeConsistency (RightVec.ofLabels quinticLevels 0 lamR xR))
    (hgso : RightGSO quinticLevels (RightVec.ofLabels quinticLevels 0 lamR xR))
    (hs : ∀ i, (xR i).s = 0) (hr : ∀ i, (xR i).InFundamentalRange)
    (hmass : rightWeight 0 lamR (∑ i : Fin 5, (xR i).weight) = 1) :
    (lamR = 0 ∧ (RightVec.ofLabels quinticLevels 0 lamR xR).rightQ quinticLevels = 2 ∧
      (∀ i, xR i = N2MinimalModelLabel.chiral (quinticLevels i) (xR i).l (xR i).l_le) ∧
      (∑ i : Fin 5, ((xR i).l : ℚ) / 5 = 2)) ∨
    (lamR = 0 ∧ (RightVec.ofLabels quinticLevels 0 lamR xR).rightQ quinticLevels = -2 ∧
      (∀ i, xR i = N2MinimalModelLabel.antiChiral (quinticLevels i) (xR i).l (xR i).l_le) ∧
      (∑ i : Fin 5, ((xR i).l : ℚ) / 5 = 2)) ∨
    (lamR = 0 ∧ (RightVec.ofLabels quinticLevels 0 lamR xR).rightQ quinticLevels = 0 ∧
      ∑ i : Fin 5, (xR i).weight = 1) ∨
    ((∃ α : Fin 5, lamR = Pi.single α 1 ∨ lamR = -Pi.single α 1) ∧
      (RightVec.ofLabels quinticLevels 0 lamR xR).rightQ quinticLevels = 1 ∧
      (∀ i, xR i = N2MinimalModelLabel.chiral (quinticLevels i) (xR i).l (xR i).l_le) ∧
      (∑ i : Fin 5, ((xR i).l : ℚ) / 5 = 1) ∧
      ∑ i : Fin 5, (xR i).weight = 1 / 2) ∨
    ((∃ α : Fin 5, lamR = Pi.single α 1 ∨ lamR = -Pi.single α 1) ∧
      (RightVec.ofLabels quinticLevels 0 lamR xR).rightQ quinticLevels = -1 ∧
      (∀ i, xR i = N2MinimalModelLabel.antiChiral (quinticLevels i) (xR i).l (xR i).l_le) ∧
      (∑ i : Fin 5, ((xR i).l : ℚ) / 5 = 1) ∧
      ∑ i : Fin 5, (xR i).weight = 1 / 2) ∨
    (IsD5Zero lamR ∧ (∑ α : Fin 5, lamR α * lamR α = 2) ∧
      (RightVec.ofLabels quinticLevels 0 lamR xR).rightQ quinticLevels = 0 ∧
      (∀ i, xR i = N2MinimalModelLabel.chiral (quinticLevels i) 0 (Nat.zero_le _))) := by
  have hne := quintic_ns_sum_weight_ne_three_eighths hs
  have hfive : ∀ {a : Fin 5 → ℚ} {c : ℚ},
      (∑ x : Fin 5, a x / ((quinticLevels x : ℚ) + 2) = c) →
      ∑ i : Fin 5, a i / 5 = c := fun {a c} h ↦ by
    simpa [quinticLevels_apply, show (3 : ℚ) + 2 = 5 by norm_num] using h
  rcases right_massless_ns_classification hrg hgso hs hr hmass with
      h1 | h2 | h3 | h4 | h5 | ⟨-, -, hw⟩ | ⟨-, -, hw⟩ | h8
  · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2.1, hfive h1.2.2.2⟩
  · exact Or.inr (Or.inl ⟨h2.1, h2.2.1, h2.2.2.1, hfive h2.2.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h4.1, h4.2.1, h4.2.2.1, hfive h4.2.2.2.1, h4.2.2.2.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h5.1, h5.2.1, h5.2.2.1, hfive h5.2.2.2.1, h5.2.2.2.2⟩))))
  · exact absurd hw hne
  · exact absurd hw hne
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h8))))

end RightMassless

/-! ### 4. Disproofs of Source Discrepancies (`version_14.tex:863` and `version_14.tex:741`) -/

section SourceDiscrepancies

/-- **Formal disproof (`version_14.tex:863`, `\bar{27}` `Δ_{R,int} = 1` typo)**:
1. Universally, any massless (`rightWeight 0 lamR Δint = 1`) vector-class (`IsD5Vector lamR`)
   right-moving state with `0 ≤ Δint` satisfies `rightGaugeWeight 0 lamR = 1 / 2` and hence
   `Δint = 1 / 2 ≠ 1`; setting `Δint = 1` makes `rightWeight 0 lamR 1 ≥ 3 / 2`.
2. Explicitly on `quinticLevels`, the `\bar{27}` chiral primary witness `l = (1, 1, 1, 1, 1)` with
   `lamR = e₁` satisfies `SatisfiesRightGaugeConsistency`, `RightGSO`, `Q_R = 1`, and
   `rightWeight = 1` with `Δ_{R,int} = 1 / 2 ≠ 1`, while `Δ_{R,int} = 1` yields `3 / 2 ≠ 1`. -/
theorem bar27_deltaR_int_eq_one_false :
    (∀ {lamR : Fin 5 → ℚ} {Δint : ℚ},
      IsD5Vector lamR → 0 ≤ Δint → rightWeight 0 lamR Δint = 1 →
      rightGaugeWeight 0 lamR = 1 / 2 ∧ Δint = 1 / 2 ∧ Δint ≠ 1) ∧
    (∀ {lamR : Fin 5 → ℚ}, IsD5Vector lamR → 3 / 2 ≤ rightWeight 0 lamR 1) ∧
    (let lamR : Fin 5 → ℚ := Pi.single 0 1
     let xR : ∀ i : Fin 5, N2MinimalModelLabel (quinticLevels i) :=
       fun i ↦ N2MinimalModelLabel.chiral (quinticLevels i) 1 (by rw [quinticLevels_apply]; decide)
     let μR := RightVec.ofLabels quinticLevels 0 lamR xR
     SatisfiesRightGaugeConsistency μR ∧ RightGSO quinticLevels μR ∧
       μR.rightQ quinticLevels = 1 ∧
       rightWeight 0 lamR (∑ i : Fin 5, (xR i).weight) = 1 ∧
       (∑ i : Fin 5, (xR i).weight) = 1 / 2 ∧
       (∑ i : Fin 5, (xR i).weight) ≠ 1 ∧
       rightWeight 0 lamR 1 ≠ 1) := by
  have hlast : (⊤ : Fin 5) = 4 := rfl
  have hvec : IsD5Vector (Pi.single 0 (1 : ℚ)) := by
    rw [isD5Vector_def, checkerboardLattice_carrier, mem_checkerboardCarrier_iff]
    refine ⟨fun α ↦ ?_, 0, ?_⟩
    · rw [Pi.sub_apply, checkerboardVector_apply]
      fin_cases α <;>
        [exact ⟨1, by simp [hlast]⟩; exact ⟨0, by simp [hlast]⟩;
         exact ⟨0, by simp [hlast]⟩; exact ⟨0, by simp [hlast]⟩;
         exact ⟨-1, by simp [hlast]⟩]
    · simp only [Fin.sum_univ_five, Pi.sub_apply, Pi.single_apply, checkerboardVector_apply, hlast]
      norm_num
  refine ⟨fun {lamR Δint} hv h0 hw ↦ ?_, fun {lamR} hv ↦ ?_, ?_⟩
  · have hle : ∑ α : Fin 5, lamR α * lamR α ≤ 2 := by
      rw [rightWeight_def, rightGaugeWeight_def] at hw
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at hw
      linarith
    have hsq := (sum_mul_self_eq_one_of_isD5Vector_le_two hv hle).1
    have hgw_eq : rightGaugeWeight 0 lamR = 1 / 2 := by
      rw [rightGaugeWeight_def]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hsq]
    rw [rightWeight_def] at hw
    have hΔ : Δint = 1 / 2 := by linarith
    exact ⟨hgw_eq, hΔ, by norm_num [hΔ]⟩
  · have hgw := half_le_rightGaugeWeight_of_isD5Vector hv
    rw [rightWeight_def]
    linarith
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [satisfiesRightGaugeConsistency_def, RightVec.ofLabels_eta, RightVec.ofLabels_lamR]
      exact ⟨zero_mem _, isD5Vector_mem_dual hvec⟩
    · rw [rightGSO_iff, RightVec.ofLabels_lamR, RightVec.rightQ_ofLabels,
        checkerboardLattice_form_checkerboardSpinor]
      refine ⟨1, ?_⟩
      simp [N2MinimalModelLabel.charge_chiral, Pi.single_apply, quinticLevels_apply]
      norm_num
    · rw [RightVec.rightQ_ofLabels]
      simp [N2MinimalModelLabel.charge_chiral, quinticLevels_apply]
      norm_num
    · rw [rightWeight_def, rightGaugeWeight_def]
      simp [N2MinimalModelLabel.weight_chiral, Pi.single_apply, quinticLevels_apply]
      norm_num
    · simp [N2MinimalModelLabel.weight_chiral, quinticLevels_apply]
      norm_num
    · simp [N2MinimalModelLabel.weight_chiral, quinticLevels_apply]
      norm_num
    · rw [rightWeight_def, rightGaugeWeight_def]
      simp [Pi.single_apply]

/-- **Formal disproof (`version_14.tex:741`, `\vec{\mu}_R · \vec{\mu}_R` typo)**:
with zero shifts (`δ = δ' = 0`), replacing `\vec{\mu}_R · \tilde{\vec{\mu}}_R` by
`\vec{\mu}_R · \vec{\mu}_R` fails both literal equality and integrality on a valid pair of
`InQuasiDiagonalClass` physical vertices (`[S]/[S]` paired with `[V]/[0]`), whereas the sharp
pairing `fullInner` with `μR'` evaluates to `0 ∈ ℤ`. -/
theorem shift_rightInner_self_identity_false :
    ∃ (μL μL' : LeftVec) (μR μR' : RightVec),
      InQuasiDiagonalClass .ss quinticLevels μL μR ∧
      InQuasiDiagonalClass .v0 quinticLevels μL' μR' ∧
      MutuallyLocalFull quinticLevels μL μL' μR μR' ∧
      LeftVec.leftInner quinticLevels (μL - 0) (μL' - 0) -
          RightVec.rightInner quinticLevels μR μR ≠
        LeftVec.leftInner quinticLevels 0 0 -
          LeftVec.leftInner quinticLevels 0 μL -
          LeftVec.leftInner quinticLevels 0 μL' ∧
      ¬∃ z : ℤ,
        LeftVec.leftInner quinticLevels (μL - 0) (μL' - 0) -
          RightVec.rightInner quinticLevels μR μR = z := by
  let μL : LeftVec := ⟨-(1 / 2), checkerboardSpinor 2, 0, fun _ ↦ 1⟩
  let μR : RightVec := ⟨0, checkerboardSpinor 5, 0, fun _ ↦ 1⟩
  let μL' := leftVectorVec quinticLevels
  let μR' : RightVec := 0
  have hlast2 : (⊤ : Fin 2) = 1 := rfl
  have hss : InQuasiDiagonalClass .ss quinticLevels μL μR := by
    rw [inQuasiDiagonalClass_def]
    refine ⟨?_, ?_, (satisfiesRightGaugeConsistency_def _).mpr
        ⟨zero_mem _, checkerboardSpinor_mem_dualCarrier⟩,
      ?_, (isQuasiDiagonalSeed_def _ _).mpr ⟨rfl, rfl⟩, rfl, ?_, ?_⟩
    · rw [satisfiesLeftN1Consistency_iff, LeftVec.mutuallyLocal_def, LeftVec.mutuallyLocal_def]
      refine ⟨⟨1, by simp [μL, checkerboardSpinor_apply]; norm_num⟩,
        ⟨1, by simp [μL, checkerboardSpinor_apply]; norm_num⟩,
        fun i ↦ (LeftVec.mutuallyLocal_def _ _ _).mpr ⟨1, by simp [μL]; norm_num⟩⟩
    · rw [leftGSO_def, LeftVec.mutuallyLocal_def, leftInner_beta0_eq, LeftVec.leftQ_def]
      exact ⟨2, by simp [μL, checkerboardSpinor_apply]; norm_num⟩
    · rw [rightGSO_iff, RightVec.rightQ_def]
      dsimp only [μR]
      rw [checkerboardLattice_form_checkerboardSpinor_self]
      exact ⟨0, by simp; norm_num⟩
    · rw [isD2Spinor_def, sub_self]; exact zero_mem _
    · rw [isD5Spinor_def, sub_self]; exact zero_mem _
  have hv0 : InQuasiDiagonalClass .v0 quinticLevels μL' μR' := by
    rw [inQuasiDiagonalClass_def]
    exact ⟨satisfiesLeftN1Consistency_leftVectorVec quinticLevels,
      leftGSO_leftVectorVec quinticLevels,
      (satisfiesRightGaugeConsistency_def _).mpr ⟨zero_mem _, zero_mem _⟩,
      rightGSO_zero quinticLevels,
      (isQuasiDiagonalSeed_def _ _).mpr
        ⟨funext fun i ↦ leftVectorVec_qL quinticLevels i,
         funext fun i ↦ leftVectorVec_sL quinticLevels i⟩,
      leftVectorVec_q quinticLevels,
      by rw [leftVectorVec_lam, isD2Vector_def, sub_self]; exact zero_mem _,
      by rw [isD5Zero_def]; exact zero_mem _⟩
  have hval :
      LeftVec.leftInner quinticLevels (μL - 0) (μL' - 0) -
          RightVec.rightInner quinticLevels μR μR = -(5 / 2 : ℚ) := by
    simp only [sub_zero, LeftVec.leftInner_def, RightVec.rightInner_def]
    simp only [μL, μL', μR, leftVectorVec_q, leftVectorVec_lam, leftVectorVec_qL, leftVectorVec_sL,
      checkerboardSpinor_apply, checkerboardVector_apply, hlast2,
      Fin.sum_univ_two, Fin.sum_univ_five]
    norm_num
  refine ⟨μL, μL', μR, μR', hss, hv0,
    mutuallyLocalFull_of_inQuasiDiagonalClass .ss .v0 quinticLevels hss hv0, ?_, ?_⟩
  · rw [hval]
    simp only [LeftVec.leftInner_zero_left]
    norm_num
  · rw [hval]
    rintro ⟨z, hz⟩
    have hZ : (-5 : ℤ) = 2 * z := by exact_mod_cast (by linarith : (-5 : ℚ) = 2 * z)
    omega

end SourceDiscrepancies

end Papers.arxiv_2406_15144
