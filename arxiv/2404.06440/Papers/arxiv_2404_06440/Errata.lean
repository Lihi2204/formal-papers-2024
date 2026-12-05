module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dima Grigoriev, "Degree of 1-dimensional
   tropical prevariety", arXiv:2404.06440, https://arxiv.org/abs/2404.06440. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.06440/README.md.
-/

public import Papers.arxiv_2404_06440.DegreeLimit
public import Papers.arxiv_2404_06440.Star

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Counterexamples for Compiled Source Discrepancies

Formalizes concrete, compiling counterexamples on the paper's exact objects for the mathematical
discrepancies documented in `README.md#formalization-notes` (alongside
`concave_edge_perturbation_not_minimal` in `DegreeLimit.lean`).

## Main declarations

* `erratum_prop_line_small_k`: counterexample to `t_V(k) = (|p| + |q|)(k - 1) + 1` in
  Proposition 2.5 (`\label{line}`) at small `k` (`(p, q) = (2, 3), k = 1`).
* `erratum_prop_line_opposite_signs`: counterexample to `t_V(k) = (|p| + |q|)(k - 1) + 1` in
  Proposition 2.5 (`\label{line}`) when `p` and `q` have opposite signs (`(p, q) = (1, -1)`).
* `erratum_remark_irrational_line`: counterexample to `t_V(k) = k(k + 1)/2` in Remark 2.6(2)
  (`(p, q) = (1, √2)` at `k = 0`).
* `erratum_lemma_edges_strict`: counterexample to strict inequality `∑ len < C` in Lemma 4.3(i)
  (`(u₁, v₁) = (-3, -4)` at `c₁ = -12` on `[0, 5]^2`).
* `erratum_cor_set_axis_endpoint`: counterexample to the active-level lower endpoint
  `c = u_l C + v_l k` in Corollary 4.4 (`(u₁, v₁) = (0, -1)`).

## Source correspondence

References to `min-plus_Hilbert-2.tex` (compiled text only):
* Proposition 2.5 (`\label{line}`, lines 321–329): `erratum_prop_line_small_k`,
  `erratum_prop_line_opposite_signs`.
* Remark 2.6(2) (line 345): `erratum_remark_irrational_line`.
* Lemma 4.3(i) (`\label{edges}`, line 1199): `erratum_lemma_edges_strict`.
* Corollary 4.4 (`\label{set}`, line 1218): `erratum_cor_set_axis_endpoint`.
-/

@[expose] public section

namespace Papers.arxiv_2404_06440

private lemma convex_line_set (p q r : ℝ) :
    Convex ℝ {x : Fin 2 → ℝ | p * x 0 + q * x 1 = r} := by
  intro x hx y hy a b _ _ hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  calc p * (a * x 0 + b * y 0) + q * (a * x 1 + b * y 1)
      = a * (p * x 0 + q * x 1) + b * (p * y 0 + q * y 1) := by ring
    _ = (a + b) * r := by rw [hx, hy]; ring
    _ = r := by rw [hab, one_mul]

/-! ### Erratum 1: Proposition 2.5 (`\label{line}`) -/

/-- For the rational line `V = {2 X₁ + 3 X₂ = 0} ⊆ ℝ²` and `k = 1`, `Int.gcd 2 3 = 1` and
`tropHilbert V 1 = 3`, whereas `(|2| + |3|)(1 - 1) + 1 = 1`. -/
theorem erratum_prop_line_small_k :
    let V : Set (Fin 2 → ℝ) := {x | (2 : ℝ) * x 0 + (3 : ℝ) * x 1 = 0}
    Int.gcd 2 3 = 1 ∧
    tropHilbert V 1 = 3 ∧
    tropHilbert V 1 ≠ ((2 : ℤ).natAbs + (3 : ℤ).natAbs) * (1 - 1) + 1 := by
  dsimp only
  have hgcd : Int.gcd 2 3 = 1 := by decide
  have htwo : ∃ x ∈ {x : Fin 2 → ℝ | (2 : ℝ) * x 0 + (3 : ℝ) * x 1 = 0},
      ∃ y ∈ {x : Fin 2 → ℝ | (2 : ℝ) * x 0 + (3 : ℝ) * x 1 = 0}, x ≠ y := by
    refine ⟨![0, 0], by simp, ![3, -2], by simp; norm_num, fun h ↦ ?_⟩
    have h0 := congrFun h 0; simp at h0
  have hval := tropHilbert_line_interval_eq (p := 2) (q := 3) (r := 0) hgcd
    (convex_line_set 2 3 0) (fun _ h ↦ h) htwo 1
  have hm : max (2 : ℤ).natAbs (max (3 : ℤ).natAbs ((2 : ℤ) + 3).natAbs) = 5 := by decide
  rw [hm] at hval
  norm_num at hval
  have hsum : ((2 : ℤ).natAbs + (3 : ℤ).natAbs) * (1 - 1) + 1 = 1 := by decide
  omega

/-- For the opposite-sign rational line `V = {X₁ - X₂ = 0} ⊆ ℝ²` and every `k ≥ 1`,
`Int.gcd 1 (-1) = 1` and `tropHilbert V k = k + 1`, whereas `(|1| + |-1|)(k - 1) + 1 = 2 * k - 1`
(distinct for all `k ≠ 2`). -/
theorem erratum_prop_line_opposite_signs (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≠ 2) :
    let V : Set (Fin 2 → ℝ) := {x | (1 : ℝ) * x 0 + (-1 : ℝ) * x 1 = 0}
    Int.gcd 1 (-1) = 1 ∧
    tropHilbert V k = k + 1 ∧
    tropHilbert V k ≠ ((1 : ℤ).natAbs + (-1 : ℤ).natAbs) * (k - 1) + 1 := by
  dsimp only
  have hgcd : Int.gcd 1 (-1) = 1 := by decide
  have htwo : ∃ x ∈ {x : Fin 2 → ℝ | (1 : ℝ) * x 0 + (-1 : ℝ) * x 1 = 0},
      ∃ y ∈ {x : Fin 2 → ℝ | (1 : ℝ) * x 0 + (-1 : ℝ) * x 1 = 0}, x ≠ y := by
    refine ⟨![0, 0], by simp, ![1, 1], by simp, fun h ↦ ?_⟩
    have h0 := congrFun h 0; simp at h0
  have hval := tropHilbert_line_interval_eq (p := 1) (q := -1) (r := 0) hgcd
    (convex_line_set 1 (-1) 0) (fun x hx ↦ by simpa using hx) htwo k
  have hm : max (1 : ℤ).natAbs (max (-1 : ℤ).natAbs ((1 : ℤ) + -1).natAbs) = 1 := by decide
  rw [hm] at hval
  have hnotle : ¬ k ≤ 1 - 1 := by omega
  simp only [hnotle, ↓reduceIte, Nat.sub_self, Nat.zero_mul, one_mul] at hval
  have hveq : {x : Fin 2 → ℝ | x 0 + -1 * x 1 = 0} =
      {x : Fin 2 → ℝ | (1 : ℝ) * x 0 + (-1 : ℝ) * x 1 = 0} := by
    ext x; simp
  rw [hveq] at hval
  have habs : (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 := by decide
  rw [habs]
  exact ⟨hgcd, hval, by omega⟩

/-! ### Erratum 2: Remark 2.6(2) -/

/-- For `p = 1`, `q = √2` (which are `ℚ`-linearly independent) and
`V = {x | x 0 + √2 * x 1 = 0} ⊆ ℝ²`, `tropHilbert V k = (k + 1) * (k + 2) / 2` for every `k`; in
particular at `k = 0`, `tropHilbert V 0 = 1 ≠ 0 * (0 + 1) / 2`. -/
theorem erratum_remark_irrational_line :
    let p : ℝ := 1
    let q : ℝ := Real.sqrt 2
    let V : Set (Fin 2 → ℝ) := {x | p * x 0 + q * x 1 = 0}
    (∀ a b : ℚ, (a : ℝ) * p + (b : ℝ) * q = 0 → a = 0 ∧ b = 0) ∧
    (∀ k : ℕ, tropHilbert V k = (k + 1) * (k + 2) / 2) ∧
    tropHilbert V 0 ≠ 0 * (0 + 1) / 2 := by
  dsimp only
  have hind : ∀ a b : ℚ, (a : ℝ) * 1 + (b : ℝ) * Real.sqrt 2 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hb : b = 0 := by
      by_contra hbnz
      let r : ℚ := -a / b
      have hq : Real.sqrt 2 = (r : ℝ) := by
        change Real.sqrt 2 = ((-a / b : ℚ) : ℝ)
        push_cast
        have hbr : (b : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hbnz
        field_simp [hbr]; linarith
      have hsqR : ((r : ℝ)) ^ 2 = (2 : ℝ) := by rw [← hq, Real.sq_sqrt (by norm_num)]
      have hsqQ : r ^ 2 = 2 := by exact_mod_cast hsqR
      have hnum_den : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
        have h1 : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 := by
          rw [← Rat.num_div_den r, div_pow] at hsqQ
          have hden_ne : ((r.den : ℚ)) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz)
          field_simp [hden_ne] at hsqQ
          linarith
        exact_mod_cast h1
      have hnat_sq : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by
        have hz : ((r.num.natAbs : ℤ)) ^ 2 = 2 * (r.den : ℤ) ^ 2 := by
          rw [Int.natAbs_sq]; exact hnum_den
        exact_mod_cast hz
      obtain ⟨k, hk⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨r.den ^ 2, hnat_sq⟩
      have hdvd_num : 2 ∣ r.num.natAbs := ⟨k, hk⟩
      have hden_sq : r.den ^ 2 = 2 * k ^ 2 := by
        have h2 : 2 * (2 * k ^ 2) = 2 * r.den ^ 2 := by
          calc 2 * (2 * k ^ 2) = (2 * k) ^ 2 := by ring
            _ = r.num.natAbs ^ 2 := by rw [← hk]
            _ = 2 * r.den ^ 2 := hnat_sq
        omega
      have hdvd_den : 2 ∣ r.den :=
        Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hden_sq⟩
      have h2_gcd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd hdvd_num hdvd_den
      rw [r.reduced] at h2_gcd; omega
    subst hb
    simp only [Rat.cast_zero, zero_mul, add_zero, mul_one, Rat.cast_eq_zero] at hab
    exact ⟨hab, rfl⟩
  have htwo : ∃ x ∈ {x : Fin 2 → ℝ | (1 : ℝ) * x 0 + Real.sqrt 2 * x 1 = 0},
      ∃ y ∈ {x : Fin 2 → ℝ | (1 : ℝ) * x 0 + Real.sqrt 2 * x 1 = 0}, x ≠ y := by
    refine ⟨![0, 0], by simp, ![-Real.sqrt 2, 1], by simp, fun h ↦ ?_⟩
    have h1 := congrFun h 1; simp at h1
  have hforall : ∀ k : ℕ,
      tropHilbert {x : Fin 2 → ℝ | (1 : ℝ) * x 0 + Real.sqrt 2 * x 1 = 0} k =
        (k + 1) * (k + 2) / 2 := fun k ↦
    tropHilbert_irrational_line_eq hind (convex_line_set 1 (Real.sqrt 2) 0)
      (fun _ h ↦ h) htwo k
  refine ⟨hind, hforall, ?_⟩
  rw [hforall 0]; norm_num

/-! ### Erratum 4: Lemma 4.3(i) (`\label{edges}`) -/

/-- Single Pythagorean ray direction `![![-3, -4]]` for the dynamic-edge length counterexample. -/
def erratumPythDirs : Fin 1 → Fin 2 → ℤ := ![ ![-3, -4] ]

/-- Threshold vector `![-12]` for the dynamic-edge length counterexample. -/
def erratumPythC : Fin 1 → ℤ := ![ -12 ]

/-- For the single ray `(-3, -4)` on `[0, 5]^2` at `c = ![(-12 : ℤ)]`, the ceiling threshold
`C_paper = ⌈√((-3)^2 + (-4)^2)⌉` equals `5`, no dynamic edge contains an inner integer point, and
`∑ l, edgeLen dirs 5 c l = C_paper` (so strict inequality `< C_paper` fails). -/
theorem erratum_lemma_edges_strict :
    let dirs := erratumPythDirs
    let c := erratumPythC
    let C_paper : ℕ :=
      Nat.ceil (∑ l : Fin 1, Real.sqrt ((dirs l 0 : ℝ) ^ 2 + (dirs l 1 : ℝ) ^ 2))
    Int.gcd (dirs 0 0) (dirs 0 1) = 1 ∧
    C_paper = 5 ∧
    (∀ l, IsDynamicEdge dirs 5 c l → ¬ HasInnerIntPoint (edgeSeg dirs 5 c l)) ∧
    ∑ l : Fin 1, edgeLen dirs 5 c l = (C_paper : ℝ) := by
  dsimp only
  have hgcd : Int.gcd (erratumPythDirs 0 0) (erratumPythDirs 0 1) = 1 := by decide
  have hno : ∀ l, IsDynamicEdge erratumPythDirs 5 erratumPythC l →
      ¬ HasInnerIntPoint (edgeSeg erratumPythDirs 5 erratumPythC l) := by
    intro l _ ⟨p, q, θ, w, hp, hq, hne_pq, hθ0, hθ1, hw⟩
    rcases Subsingleton.elim l 0 with rfl
    have hwev := congrFun hw
    have hp0 := hp.1.1; have hp1 := hp.1.2.2.1; have hpeq := hp.2
    have hq0 := hq.1.1; have hq1 := hq.1.2.2.1; have hqeq := hq.2
    simp only [erratumPythDirs, erratumPythC, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_neg, Int.cast_ofNat] at hpeq hqeq
    have hw_line : (-3 : ℝ) * (w 0 : ℝ) + (-4 : ℝ) * (w 1 : ℝ) = -12 := by
      rw [hwev 0, hwev 1]; linear_combination (1 - θ) * hpeq + θ * hqeq
    have hw0_pos : 0 < w 0 := by
      have hpos : (0 : ℝ) < (w 0 : ℝ) := by
        rw [hwev 0]
        by_cases hp0z : p 0 = 0
        · by_cases hq0z : q 0 = 0
          · exfalso
            exact hne_pq (funext fun j ↦ by fin_cases j <;> simp <;> linarith)
          · have hq0_pos : 0 < q 0 := lt_of_le_of_ne hq0 (Ne.symm hq0z)
            nlinarith
        · have hp0_pos : 0 < p 0 := lt_of_le_of_ne hp0 (Ne.symm hp0z)
          nlinarith
      exact_mod_cast hpos
    have hw1_pos : 0 < w 1 := by
      have hpos : (0 : ℝ) < (w 1 : ℝ) := by
        rw [hwev 1]
        by_cases hp1z : p 1 = 0
        · by_cases hq1z : q 1 = 0
          · exfalso
            exact hne_pq (funext fun j ↦ by fin_cases j <;> simp <;> linarith)
          · have hq1_pos : 0 < q 1 := lt_of_le_of_ne hq1 (Ne.symm hq1z)
            nlinarith
        · have hp1_pos : 0 < p 1 := lt_of_le_of_ne hp1 (Ne.symm hp1z)
          nlinarith
      exact_mod_cast hpos
    have hzeq : -3 * (w 0 : ℤ) + -4 * (w 1 : ℤ) = -12 := by exact_mod_cast hw_line
    omega
  have hp : ![(0 : ℝ), 3] ∈ edgeSeg erratumPythDirs 5 erratumPythC 0 := by
    refine ⟨mem_starPolyhedron.mpr ?_, ?_⟩
    · refine ⟨by simp, by simp, by simp, by simp; norm_num, ?_⟩
      intro l; rcases Subsingleton.elim l 0 with rfl
      simp [erratumPythDirs, erratumPythC]; norm_num
    · simp [erratumPythDirs, erratumPythC]; norm_num
  have hq : ![(4 : ℝ), 0] ∈ edgeSeg erratumPythDirs 5 erratumPythC 0 := by
    refine ⟨mem_starPolyhedron.mpr ?_, ?_⟩
    · refine ⟨by simp, by simp; norm_num, by simp, by simp, ?_⟩
      intro l; rcases Subsingleton.elim l 0 with rfl
      simp [erratumPythDirs, erratumPythC]; norm_num
    · simp [erratumPythDirs, erratumPythC]; norm_num
  have hpq : ![(0 : ℝ), 3] ≠ ![(4 : ℝ), 0] := fun h ↦ by
    have := congrFun h 0; simp at this
  have hmid : ![(2 : ℝ), 3 / 2] ∈ edgeSeg erratumPythDirs 5 erratumPythC 0 := by
    refine ⟨mem_starPolyhedron.mpr ?_, ?_⟩
    · refine ⟨by simp, by simp; norm_num, by simp; norm_num, by simp; norm_num, ?_⟩
      intro l; rcases Subsingleton.elim l 0 with rfl
      simp [erratumPythDirs, erratumPythC]; norm_num
    · simp [erratumPythDirs, erratumPythC]; norm_num
  have hdyn : IsDynamicEdge erratumPythDirs 5 erratumPythC 0 :=
    ⟨![0, 3], ![4, 0], hp, hq, hpq, ![(2 : ℝ), 3 / 2], hmid,
      by simp, by simp; norm_num, by simp, by simp; norm_num⟩
  have hlen_ge : (5 : ℝ) ≤ edgeLen erratumPythDirs 5 erratumPythC 0 := by
    rw [edgeLen_def]
    have hbdd : BddAbove ({0} ∪ {d : ℝ | IsDynamicEdge erratumPythDirs 5 erratumPythC 0 ∧
        ∃ p ∈ edgeSeg erratumPythDirs 5 erratumPythC 0,
          ∃ q ∈ edgeSeg erratumPythDirs 5 erratumPythC 0, d = euclidDist2 p q}) := by
      refine ⟨Real.sqrt 50, ?_⟩
      rintro d (rfl | ⟨_, p', hp', q', hq', rfl⟩)
      · exact Real.sqrt_nonneg _
      · rw [euclidDist2_def]
        refine Real.sqrt_le_sqrt ?_
        have hp0a := hp'.1.1; have hp0b := hp'.1.2.1; have hp1a := hp'.1.2.2.1
        have hp1b := hp'.1.2.2.2.1; have hq0a := hq'.1.1; have hq0b := hq'.1.2.1
        have hq1a := hq'.1.2.2.1; have hq1b := hq'.1.2.2.2.1
        have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
        rw [h5] at hp0b hp1b hq0b hq1b
        have hdx1 : -5 ≤ p' 0 - q' 0 := by linarith
        have hdx2 : p' 0 - q' 0 ≤ 5 := by linarith
        have hdy1 : -5 ≤ p' 1 - q' 1 := by linarith
        have hdy2 : p' 1 - q' 1 ≤ 5 := by linarith
        nlinarith
    have h25 : euclidDist2 ![(0 : ℝ), 3] ![(4 : ℝ), 0] = 5 := by
      rw [euclidDist2_def]
      have hsq : ((![(0 : ℝ), 3] 0 - ![(4 : ℝ), 0] 0) ^ 2 +
          (![(0 : ℝ), 3] 1 - ![(4 : ℝ), 0] 1) ^ 2) = (5 : ℝ) ^ 2 := by simp; norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    exact h25 ▸ le_csSup hbdd (Or.inr ⟨hdyn, ![(0 : ℝ), 3], hp, ![(4 : ℝ), 0], hq, rfl⟩)
  have hlen_le : edgeLen erratumPythDirs 5 erratumPythC 0 ≤ (5 : ℝ) := by
    rw [edgeLen_def]
    refine csSup_le (Set.insert_nonempty _ _) ?_
    rintro d (rfl | ⟨_, p', hp', q', hq', rfl⟩)
    · norm_num
    · rw [euclidDist2_def]
      have hsq5 : Real.sqrt ((5 : ℝ) ^ 2) = 5 := Real.sqrt_sq (by norm_num)
      rw [← hsq5]
      refine Real.sqrt_le_sqrt ?_
      have hp0a := hp'.1.1; have hp1a := hp'.1.2.2.1; have hpeq := hp'.2
      have hq0a := hq'.1.1; have hq1a := hq'.1.2.2.1; have hqeq := hq'.2
      simp only [erratumPythDirs, erratumPythC, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_neg, Int.cast_ofNat] at hpeq hqeq
      have hp0_le : p' 0 ≤ 4 := by linarith
      have hq0_le : q' 0 ≤ 4 := by linarith
      have hdx1 : -4 ≤ p' 0 - q' 0 := by linarith
      have hdx2 : p' 0 - q' 0 ≤ 4 := by linarith
      have hdy : 4 * (p' 1 - q' 1) = -3 * (p' 0 - q' 0) := by linarith
      have hsq_id : 16 * ((p' 0 - q' 0) ^ 2 + (p' 1 - q' 1) ^ 2) = 25 * (p' 0 - q' 0) ^ 2 := by
        linear_combination (4 * (p' 1 - q' 1) - 3 * (p' 0 - q' 0)) * hdy
      nlinarith
  have hsum_sqrt :
      ∑ l : Fin 1, Real.sqrt ((erratumPythDirs l 0 : ℝ) ^ 2 + (erratumPythDirs l 1 : ℝ) ^ 2) =
        5 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, erratumPythDirs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_ofNat]
    have hsq : ((-3 : ℝ) ^ 2 + (-4 : ℝ) ^ 2) = (5 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hC :
      Nat.ceil (∑ l : Fin 1,
        Real.sqrt ((erratumPythDirs l 0 : ℝ) ^ 2 + (erratumPythDirs l 1 : ℝ) ^ 2)) = 5 := by
    rw [hsum_sqrt]; exact Nat.ceil_natCast 5
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hC ⊢
  rw [hC]
  exact ⟨hgcd, rfl, hno, le_antisymm hlen_le hlen_ge⟩

/-! ### Erratum 5: Corollary 4.4 (`\label{set}`) -/

/-- Axis-aligned ray direction `![![0, -1]]` for the greedy-peeling boundary counterexample. -/
def erratumAxisDirs : Fin 1 → Fin 2 → ℤ := ![ ![0, -1] ]

private lemma erratumAxis_not_dyn (k : ℕ) (c : Fin 1 → ℤ) (hc : c 0 = -(k : ℤ)) :
    ¬ IsDynamicEdge erratumAxisDirs k c 0 := by
  rintro ⟨_, _, _, _, _, r_pt, hr, _, _, _, hr1⟩
  have heq := hr.2
  simp only [erratumAxisDirs, hc, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero,
    zero_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul, zero_add, Int.cast_natCast] at heq
  linarith

/-- When `(u₀, v₀) = (0, -1)` (`u₀ ≥ 0, v₀ < 0`) and `k ≥ starConst dirs`, the lower endpoint
`u₀ * C + v₀ * k = -k` cannot support a dynamic edge in `[0, k]^2` (since `-y = -k` lies on the
static top edge `y = k`), so level `c = -k` is never active in `starPeelSteps`. -/
theorem erratum_cor_set_axis_endpoint (k : ℕ) (hk : starConst erratumAxisDirs ≤ k) :
    let dirs := erratumAxisDirs
    let endpoint : ℤ := dirs 0 0 * (starConst dirs : ℤ) + dirs 0 1 * (k : ℤ)
    endpoint = -(k : ℤ) ∧
    (∀ c : Fin 1 → ℤ, c 0 = endpoint → ¬ IsDynamicEdge dirs k c 0) ∧
    (∀ step ∈ starPeelSteps dirs k, step.2.2 ≠ endpoint) := by
  dsimp only
  have hend : erratumAxisDirs 0 0 * (starConst erratumAxisDirs : ℤ) +
      erratumAxisDirs 0 1 * (k : ℤ) = -(k : ℤ) := by
    simp [erratumAxisDirs]
  have hinj : Function.Injective erratumAxisDirs := fun a b _ ↦ Subsingleton.elim a b
  have hgcd : ∀ l, Int.gcd (erratumAxisDirs l 0) (erratumAxisDirs l 1) = 1 := fun l ↦ by
    fin_cases l; decide
  have hneg : ∀ l, erratumAxisDirs l 0 < 0 ∨ erratumAxisDirs l 1 < 0 := fun l ↦ by
    fin_cases l; exact Or.inr (by simp [erratumAxisDirs])
  have hinit_ge : -(k : ℤ) ≤ starCInit erratumAxisDirs 0 := by
    rw [starCInit_def]
    have hmin : min (erratumAxisDirs 0 0) (erratumAxisDirs 0 1) = -1 := by decide
    rw [hmin]
    have hk_z : (starConst erratumAxisDirs : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    omega
  have hcf_ge : -(k : ℤ) ≤ starPeelFinalC erratumAxisDirs k 0 :=
    starPeelFinalC_ge_of_not_dyn (erratumAxis_not_dyn k) hinit_ge
  refine ⟨hend, ?_, fun step hmem ↦ ?_⟩
  · intro c hc; rw [hend] at hc; exact erratumAxis_not_dyn k c hc
  · obtain ⟨_, _, hcf, _⟩ := mem_starPeelSteps_spec hinj hgcd hneg k hmem
    have h0 : step.1 = 0 := Subsingleton.elim step.1 0
    rw [h0] at hcf
    rw [hend]; omega

end Papers.arxiv_2404_06440
