module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Jie Xue, "An $O(n \log
   n)$-Time Approximation Scheme for Geometric Many-to-Many Matching", arXiv:2402.15837,
   https://arxiv.org/abs/2402.15837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2402_15837.CoordRefine
public import Papers.arxiv_2402_15837.Defs
public import Papers.arxiv_2402_15837.FirstReduction
public import Papers.arxiv_2402_15837.LocalPartition
public import Papers.arxiv_2402_15837.SortedSubset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second Reduction: Spatial Grid Shifting (Section 3.2)

This module formalizes Section 3.2 (`main.tex:437-521`):
- **Observation 10 (`obs-manycomp`, `main.tex:460-472`)**: every optimal edge `e ∈ E*` is
  compatible with at least `(r - 1)^d` shift tuples in `[r]^d`, where `r = ⌈4d/ε⌉`.
- **Observation 11 (`obs-onegoodtuple`, `main.tex:476-501`)**: some shift tuple `σ ∈ [r]^d`
  satisfies `∑_{Q ∈ Q_σ} opt(Q) ≤ (1 + ε/4) · opt(R)`.
- **Lemma 9 (`lem-second`, `main.tex:444-447`)**: linear-time `O_ε(|R|)` reduction from
  subproblems `Prob(R)` with `Δ_R ≤ (3/ε)^{⌈3/ε⌉}` to well-structured subproblems `Prob(Q)` with
  bounding-box side length `W_Q ≤ 2 ⌈4d/ε⌉ (3/ε)^{⌈3/ε⌉} · min_{p ∈ Q} pen(p)`.

## Main definitions

- `secondGridSteps`, `secondGridCellSize`, `secondGridOffset`, `IsCompatible`,
  `compatibleTuples`, `secondGridPart`: shifted `d`-dimensional grid and partitions.
- `secondReductionAlgo`, `secondReductionConst`: `O_{d,ε}(|R|)` algorithm and constant for Lemma 9.

## Main results

- `card_compatibleTuples_ge` (**Observation 10**).
- `exists_good_secondGridShift` (**Observation 11**).
- `secondReductionAlgo_spec` (**Lemma 9**).
-/

public section

namespace Papers.arxiv_2402_15837

open scoped ENNReal
open Cslib.Algorithms.Lean

/-! ### Section 3.2 Definitions and Observations 10 & 11 -/

section SecondReductionDefs

variable {d : ℕ} {p : ℝ≥0∞}

/-- Grid shift count `r = ⌈4d / ε⌉` per dimension for the second reduction (`main.tex:456`). -/
public noncomputable def secondGridSteps (d : ℕ) (ε : ℝ) : ℕ :=
  ⌈4 * (d : ℝ) / ε⌉₊

/-- Explicit ceiling formula for `secondGridSteps`. -/
theorem secondGridSteps_eq (d : ℕ) (ε : ℝ) : secondGridSteps d ε = ⌈4 * (d : ℝ) / ε⌉₊ := by
  rfl

/-- For `0 < d` and `0 < ε ≤ 1`, `4 ≤ secondGridSteps d ε`. -/
theorem four_le_secondGridSteps {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    4 ≤ secondGridSteps d ε := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h4 : (4 : ℝ) ≤ 4 * (d : ℝ) / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  unfold secondGridSteps
  exact_mod_cast h4.trans (Nat.le_ceil (4 * (d : ℝ) / ε))

/-- For `1 ≤ d` and `0 < ε`, `0 < secondGridSteps d ε`. -/
theorem secondGridSteps_pos {d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) :
    0 < secondGridSteps d ε := by
  unfold secondGridSteps
  have hpos : (0 : ℝ) < 4 * (d : ℝ) / ε := by positivity
  exact Nat.ceil_pos.mpr hpos

/-- Grid cell side-length `w = 2 · r · φ_max` (`main.tex:456`). -/
public noncomputable def secondGridCellSize (d : ℕ) (ε : ℝ) (φmax : ℝ) : ℝ :=
  2 * (secondGridSteps d ε : ℝ) * φmax

/-- Grid offset vector `(k_1 · 2φ, ..., k_d · 2φ)` for `σ ∈ [r]^d` (`main.tex:457`). -/
public noncomputable def secondGridOffset (d : ℕ) (ε : ℝ) (φmax : ℝ)
    (σ : Fin d → Fin (secondGridSteps d ε)) : Fin d → ℝ :=
  fun j => (((σ j).1 + 1 : ℕ) : ℝ) * (2 * φmax)

/-- An edge `e = s(x, y)` is compatible with shift tuple `σ ∈ [r]^d` if its endpoints fall in the
same cell of `Γ_w(k_1 · 2φ, ..., k_d · 2φ)` (`main.tex:457`). -/
public def IsCompatible (ε : ℝ) (φmax : ℝ)
    (σ : Fin d → Fin (secondGridSteps d ε)) (e : Sym2 (LpPoint d p)) : Prop :=
  e.lift ⟨fun x y =>
    gridCellIdx d p (secondGridCellSize d ε φmax) (secondGridOffset d ε φmax σ) x =
      gridCellIdx d p (secondGridCellSize d ε φmax) (secondGridOffset d ε φmax σ) y,
    fun _ _ => propext eq_comm⟩

/-- Characterization of `IsCompatible` on `s(x, y)`. -/
theorem isCompatible_mk_iff (ε : ℝ) (φmax : ℝ)
    (σ : Fin d → Fin (secondGridSteps d ε)) (x y : LpPoint d p) :
    IsCompatible ε φmax σ s(x, y) ↔
      gridCellIdx d p (secondGridCellSize d ε φmax) (secondGridOffset d ε φmax σ) x =
        gridCellIdx d p (secondGridCellSize d ε φmax) (secondGridOffset d ε φmax σ) y := by
  rfl

/-- Set of shift tuples `σ ∈ [r]^d` compatible with edge `e` (`main.tex:460-461`). -/
public noncomputable def compatibleTuples (ε : ℝ) (φmax : ℝ)
    (e : Sym2 (LpPoint d p)) : Finset (Fin d → Fin (secondGridSteps d ε)) := by
  classical
  exact Finset.univ.filter fun σ => IsCompatible ε φmax σ e

/-- Membership in `compatibleTuples`. -/
theorem mem_compatibleTuples_iff (ε : ℝ) (φmax : ℝ) (e : Sym2 (LpPoint d p))
    (σ : Fin d → Fin (secondGridSteps d ε)) :
    σ ∈ compatibleTuples ε φmax e ↔ IsCompatible ε φmax σ e := by
  classical
  simp [compatibleTuples]

/-- Partition `Q_σ` of `R` induced by `Γ_w(k_1 · 2φ, ..., k_d · 2φ)` (`main.tex:474`). -/
public noncomputable def secondGridPart (R : Finset (LpPoint d p)) (ε : ℝ)
    (pen : LpPoint d p → ℝ) (σ : Fin d → Fin (secondGridSteps d ε)) :
    Finset (Finset (LpPoint d p)) := by
  classical
  let φmax := maxPen R pen
  let idx (x : LpPoint d p) : Fin d → ℤ :=
    gridCellIdx d p (secondGridCellSize d ε φmax) (secondGridOffset d ε φmax σ) x
  exact (R.image idx).image fun t => R.filter fun x => idx x = t

end SecondReductionDefs

section SecondReductionMath

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}

/-- 1D uniqueness lemma for a pair of reals separated by at most `1` on a grid of width `r ≥ 1`. -/
private theorem card_sameCell1D_ge {r : ℕ} (hr : 1 ≤ r) {u v : ℝ} (huv : |u - v| ≤ 1) :
    r - 1 ≤ (Finset.univ.filter fun k : Fin r =>
      gridCellIdx1D (r : ℝ) ((k.1 + 1 : ℕ) : ℝ) u =
        gridCellIdx1D (r : ℝ) ((k.1 + 1 : ℕ) : ℝ) v).card := by
  classical
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  let a := min u v
  let b := max u v
  have hab_le : a ≤ b := min_le_max
  have hab_diff : b - a ≤ 1 := by
    have hba : b - a = |u - v| := by
      simp only [a, b]
      rcases le_total u v with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    linarith
  let K : Finset (Fin r) := Finset.univ.filter fun k : Fin r =>
    gridCellIdx1D (r : ℝ) ((k.1 + 1 : ℕ) : ℝ) u =
      gridCellIdx1D (r : ℝ) ((k.1 + 1 : ℕ) : ℝ) v
  have hbad_sub : ∀ k₁ k₂ : Fin r, k₁ ∉ K → k₂ ∉ K → k₁ = k₂ := by
    intro k₁ k₂ h₁ h₂
    have hex : ∀ k : Fin r, k ∉ K →
        ∃ t : ℤ, a < ((t * (r : ℤ) + ((k.1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) ∧
          ((t * (r : ℤ) + ((k.1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ b := by
      intro k hk
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      let c : ℝ := ((k.1 + 1 : ℕ) : ℝ)
      have hne : gridCellIdx1D (r : ℝ) c a ≠ gridCellIdx1D (r : ℝ) c b := by
        rcases le_total u v with h | h
        · rw [show a = u from min_eq_left h, show b = v from max_eq_right h]; exact hk
        · rw [show a = v from min_eq_right h, show b = u from max_eq_left h]; exact Ne.symm hk
      have hle_fl : gridCellIdx1D (r : ℝ) c a ≤ gridCellIdx1D (r : ℝ) c b := by
        rw [gridCellIdx1D_eq_floor, gridCellIdx1D_eq_floor]
        exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hr_pos.le)
      have hlt_fl : ⌊(a - c) / (r : ℝ)⌋ < ⌊(b - c) / (r : ℝ)⌋ := by
        simpa [gridCellIdx1D_eq_floor] using lt_of_le_of_ne hle_fl hne
      have hc_cast : c = ((k.1 : ℕ) : ℝ) + 1 := by simp [c]
      refine ⟨⌊(b - c) / (r : ℝ)⌋, ?_, ?_⟩
      · have h1 : (⌊(a - c) / (r : ℝ)⌋ : ℝ) + 1 ≤ (⌊(b - c) / (r : ℝ)⌋ : ℝ) := by
          exact_mod_cast hlt_fl
        have h2 : (a - c) / (r : ℝ) < (⌊(a - c) / (r : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
        have h3 : (a - c) / (r : ℝ) < (⌊(b - c) / (r : ℝ)⌋ : ℝ) := lt_of_lt_of_le h2 h1
        have h4 := (div_lt_iff₀ hr_pos).mp h3
        push_cast; linarith
      · have h1 : (⌊(b - c) / (r : ℝ)⌋ : ℝ) ≤ (b - c) / (r : ℝ) := Int.floor_le _
        have h2 := (le_div_iff₀ hr_pos).mp h1
        push_cast; linarith
    obtain ⟨t₁, ha₁, hb₁⟩ := hex k₁ h₁
    obtain ⟨t₂, ha₂, hb₂⟩ := hex k₂ h₂
    let z₁ : ℤ := t₁ * (r : ℤ) + ((k₁.1 + 1 : ℕ) : ℤ)
    let z₂ : ℤ := t₂ * (r : ℤ) + ((k₂.1 + 1 : ℕ) : ℤ)
    have hz_diff : |(z₁ : ℝ) - (z₂ : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hz_eq : z₁ = z₂ := by
      have hlt1 : z₁ - z₂ < 1 := by exact_mod_cast (abs_lt.mp hz_diff).2
      have hgt1 : -1 < z₁ - z₂ := by exact_mod_cast (abs_lt.mp hz_diff).1
      omega
    have hmod : (k₁.1 + 1 : ℤ) % (r : ℤ) = (k₂.1 + 1 : ℤ) % (r : ℤ) := by
      have h1 : z₁ % (r : ℤ) = ((k₁.1 + 1 : ℕ) : ℤ) % (r : ℤ) := by simp [z₁]
      have h2 : z₂ % (r : ℤ) = ((k₂.1 + 1 : ℕ) : ℤ) % (r : ℤ) := by simp [z₂]
      have h3 := congrArg (· % (r : ℤ)) hz_eq
      rw [h1, h2] at h3
      exact_mod_cast h3
    have hnat : (k₁.1 + 1) % r = (k₂.1 + 1) % r := by
      have h1 : ((k₁.1 + 1 : ℕ) : ℤ) % (r : ℤ) = ((k₂.1 + 1 : ℕ) : ℤ) % (r : ℤ) := by
        simpa using hmod
      exact_mod_cast h1
    have hhi₁ : k₁.1 < r := k₁.2
    have hhi₂ : k₂.1 < r := k₂.2
    apply Fin.ext
    by_cases hc₁ : k₁.1 + 1 = r
    · by_cases hc₂ : k₂.1 + 1 = r
      · omega
      · have hlt₂ : k₂.1 + 1 < r := by omega
        rw [hc₁, Nat.mod_self, Nat.mod_eq_of_lt hlt₂] at hnat
        omega
    · have hlt₁ : k₁.1 + 1 < r := by omega
      by_cases hc₂ : k₂.1 + 1 = r
      · rw [hc₂, Nat.mod_self, Nat.mod_eq_of_lt hlt₁] at hnat
        omega
      · have hlt₂ : k₂.1 + 1 < r := by omega
        rw [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hnat
        omega
  have hbad_card : (Finset.univ \ K).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k₁ hk₁ k₂ hk₂
    exact hbad_sub k₁ k₂ (Finset.mem_sdiff.mp hk₁).2 (Finset.mem_sdiff.mp hk₂).2
  have hcard_univ : (Finset.univ : Finset (Fin r)).card = r := Fintype.card_fin r
  have hsum_card : K.card + (Finset.univ \ K).card = r := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K)
    omega
  change r - 1 ≤ K.card
  omega

/-- **Observation 10 (`obs-manycomp`, `main.tex:460-472`)**: Every edge `e` in an optimal solution
`E*` of `Prob(R)` is compatible with at least `(r - 1)^d` tuples in `[r]^d`, where `r = ⌈4d/ε⌉`. -/
theorem card_compatibleTuples_ge {R : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {ε : ℝ} {pen : LpPoint d p → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hpen_pos : ∀ x ∈ R, 0 < pen x)
    {Estar : Finset (Sym2 (LpPoint d p))} (hopt : IsOptimalPen R cl pen Estar)
    {e : Sym2 (LpPoint d p)} (he : e ∈ Estar) :
    (secondGridSteps d ε - 1) ^ d ≤ (compatibleTuples ε (maxPen R pen) e).card := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    simp only [pow_zero]
    refine Finset.card_pos.mpr ⟨Fin.elim0, ?_⟩
    rw [mem_compatibleTuples_iff]
    induction e using Sym2.ind with
    | _ x y =>
      rw [isCompatible_mk_iff]
      funext j
      exact Fin.elim0 j
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    let r := secondGridSteps d ε
    have hr4 : 4 ≤ r := four_le_secondGridSteps hd hε hε1
    have hEsub : Estar ⊆ edgeSet R cl := (isOptimalPen_iff.mp hopt).1
    have heR := hEsub he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet_iff] at heR
      have hφmax_pos : 0 < maxPen R pen := (hpen_pos x heR.1).trans_le (le_maxPen heR.1)
      have h2φ_pos : 0 < 2 * maxPen R pen := by linarith
      have hlen_le : dist x y ≤ 2 * maxPen R pen := by
        have hfact := edgeLen_le_add_pen_of_isOptimalPen (fun z hz => (hpen_pos z hz).le) hopt he
        linarith [le_maxPen (pen := pen) heR.1, le_maxPen (pen := pen) heR.2.1]
      let K : Fin d → Finset (Fin r) := fun j =>
        Finset.univ.filter fun k : Fin r =>
          gridCellIdx1D (r : ℝ) ((k.1 + 1 : ℕ) : ℝ) (x j / (2 * maxPen R pen)) =
            gridCellIdx1D (r : ℝ) ((k.1 + 1 : ℕ) : ℝ) (y j / (2 * maxPen R pen))
      have hrescaled_idx : ∀ (j : Fin d) (k : Fin r) (z : ℝ),
          gridCellIdx1D (secondGridCellSize d ε (maxPen R pen))
            (((k.1 + 1 : ℕ) : ℝ) * (2 * maxPen R pen)) z =
          gridCellIdx1D (r : ℝ) ((k.1 + 1 : ℕ) : ℝ) (z / (2 * maxPen R pen)) := by
        intro j k z
        rw [gridCellIdx1D_eq_floor, gridCellIdx1D_eq_floor]
        congr 1
        unfold secondGridCellSize
        change (z - ((k.1 + 1 : ℕ) : ℝ) * (2 * maxPen R pen)) / (2 * (r : ℝ) * maxPen R pen) =
          (z / (2 * maxPen R pen) - ((k.1 + 1 : ℕ) : ℝ)) / (r : ℝ)
        field_simp [h2φ_pos.ne']
      have hcomp_eq : compatibleTuples ε (maxPen R pen) s(x, y) = Fintype.piFinset K := by
        ext σ
        rw [mem_compatibleTuples_iff, isCompatible_mk_iff, Fintype.mem_piFinset, funext_iff]
        refine forall_congr' fun j => ?_
        rw [gridCellIdx_apply, gridCellIdx_apply]
        simp only [secondGridOffset, K, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hrescaled_idx j (σ j) (x j), hrescaled_idx j (σ j) (y j)]
      rw [hcomp_eq, Fintype.card_piFinset]
      have hK_ge : ∀ j : Fin d, r - 1 ≤ (K j).card := by
        intro j
        have hcoord : |x j / (2 * maxPen R pen) - y j / (2 * maxPen R pen)| ≤ 1 := by
          have h1 : |x j - y j| ≤ 2 * maxPen R pen := (abs_sub_le_dist x y j).trans hlen_le
          have h2 : x j / (2 * maxPen R pen) - y j / (2 * maxPen R pen) =
              (x j - y j) / (2 * maxPen R pen) := by ring
          rw [h2, abs_div, abs_of_pos h2φ_pos, div_le_one h2φ_pos]
          exact h1
        exact card_sameCell1D_ge (by omega) hcoord
      calc (r - 1) ^ d = ∏ _j : Fin d, (r - 1) := by simp
        _ ≤ ∏ j : Fin d, (K j).card := Finset.prod_le_prod (fun j _ => hK_ge j)

/-- Elementary power-difference bound: `r^d - (r - 1)^d ≤ d * r^(d - 1)` for `1 ≤ r` and `1 ≤ d`. -/
private theorem pow_sub_pred_pow_le {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    (r : ℝ) ^ d - ((r - 1 : ℕ) : ℝ) ^ d ≤ (d : ℝ) * (r : ℝ) ^ (d - 1) := by
  have hrm1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hr
  rw [hrm1]
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have ih' := ih (by omega)
      have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have h1 : ((r : ℝ) - 1) ^ (k' + 1) ≤ (r : ℝ) ^ (k' + 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (k' + 1)
      have h2 : (r : ℝ) ^ (k' + 2) - ((r : ℝ) - 1) ^ (k' + 2) =
          (r : ℝ) * ((r : ℝ) ^ (k' + 1) - ((r : ℝ) - 1) ^ (k' + 1)) + ((r : ℝ) - 1) ^ (k' + 1) := by
        ring
      have h3 : (r : ℝ) * ((r : ℝ) ^ (k' + 1) - ((r : ℝ) - 1) ^ (k' + 1)) ≤
          (r : ℝ) * (((k' + 1 : ℕ) : ℝ) * (r : ℝ) ^ k') :=
        mul_le_mul_of_nonneg_left ih' (by linarith)
      have h4 : (r : ℝ) * (((k' + 1 : ℕ) : ℝ) * (r : ℝ) ^ k') + (r : ℝ) ^ (k' + 1) =
          (((k' + 2 : ℕ) : ℝ)) * (r : ℝ) ^ (k' + 1) := by
        push_cast; ring
      simpa only [Nat.add_sub_cancel] using (by linarith :
        (r : ℝ) ^ (k' + 2) - ((r : ℝ) - 1) ^ (k' + 2) ≤ ((k' + 2 : ℕ) : ℝ) * (r : ℝ) ^ (k' + 1))

omit [Fact (1 ≤ p)] in
/-- Basic partition properties of `secondGridPart R ε pen σ`. -/
theorem secondGridPart_properties {R : Finset (LpPoint d p)} {ε : ℝ}
    {pen : LpPoint d p → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hpen_pos : ∀ x ∈ R, 0 < pen x) (σ : Fin d → Fin (secondGridSteps d ε)) :
    (secondGridPart R ε pen σ : Set (Finset (LpPoint d p))).PairwiseDisjoint id ∧
    (secondGridPart R ε pen σ).biUnion id = R ∧
    ∀ Q ∈ secondGridPart R ε pen σ,
      Q.Nonempty ∧ Q ⊆ R ∧
      boxSide Q ≤ 2 * (secondGridSteps d ε : ℝ) * maxPen R pen := by
  classical
  let φmax := maxPen R pen
  let w := secondGridCellSize d ε φmax
  let offset := secondGridOffset d ε φmax σ
  let idx (x : LpPoint d p) : Fin d → ℤ := gridCellIdx d p w offset x
  have hmem_part : ∀ Q, Q ∈ secondGridPart R ε pen σ ↔
      ∃ t ∈ R.image idx, R.filter (fun x => idx x = t) = Q := by
    intro Q; simp [secondGridPart, idx, w, offset, φmax]
  refine ⟨?_, ?_, ?_⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ hne
    rw [Finset.mem_coe, hmem_part] at hQ₁ hQ₂
    obtain ⟨t₁, _, rfl⟩ := hQ₁
    obtain ⟨t₂, _, rfl⟩ := hQ₂
    have htne : t₁ ≠ t₂ := fun h => hne (by rw [h])
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [id_eq, Finset.mem_filter] at hx₁ hx₂
    exact htne (hx₁.2.symm.trans hx₂.2)
  · ext x
    simp only [Finset.mem_biUnion, id_eq, hmem_part]
    constructor
    · rintro ⟨Q, ⟨t, _, rfl⟩, hx⟩
      exact (Finset.mem_filter.mp hx).1
    · intro hx
      exact ⟨R.filter fun y => idx y = idx x, ⟨idx x, Finset.mem_image_of_mem idx hx, rfl⟩,
        Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  · intro Q hQ
    rw [hmem_part] at hQ
    obtain ⟨t, ht, rfl⟩ := hQ
    obtain ⟨x₀, hx₀R, rfl⟩ := Finset.mem_image.mp ht
    have hQne : (R.filter fun x => idx x = idx x₀).Nonempty :=
      ⟨x₀, Finset.mem_filter.mpr ⟨hx₀R, rfl⟩⟩
    have hQsub : R.filter (fun x => idx x = idx x₀) ⊆ R := Finset.filter_subset _ _
    refine ⟨hQne, hQsub, ?_⟩
    by_cases hd0 : d = 0
    · subst hd0
      have hbox0 : boxSide (R.filter fun x => idx x = idx x₀) ≤ 0 := by
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        rw [zero_add]
        exact boxSide_le_of_forall_mem_gridCell (offset := fun _ => 0) (t := fun _ => 0) hδ.le
          fun x _ => (mem_gridCell_iff hδ (fun _ => 0) (fun _ => 0) x).mpr
            (funext fun i => Fin.elim0 i)
      have hφ_nn : 0 ≤ φmax := (hpen_pos x₀ hx₀R).le.trans (le_maxPen hx₀R)
      have hprod_nn : 0 ≤ 2 * (secondGridSteps 0 ε : ℝ) * φmax := by positivity
      linarith
    · have hd : 0 < d := Nat.pos_of_ne_zero hd0
      have hr4 : 4 ≤ secondGridSteps d ε := four_le_secondGridSteps hd hε hε1
      have hφ_pos : 0 < φmax := (hpen_pos x₀ hx₀R).trans_le (le_maxPen hx₀R)
      have hw_pos : 0 < w := by
        unfold w secondGridCellSize
        have hr_pos : (0 : ℝ) < (secondGridSteps d ε : ℝ) := by
          exact_mod_cast (by omega : 0 < secondGridSteps d ε)
        positivity
      have hmem_cell : ∀ x ∈ R.filter (fun y => idx y = idx x₀),
          x ∈ gridCell d p w offset (idx x₀) := fun x hx =>
        (mem_gridCell_iff hw_pos offset (idx x₀) x).mpr (Finset.mem_filter.mp hx).2
      exact boxSide_le_of_forall_mem_gridCell hw_pos.le hmem_cell

/-- **Observation 11 (`obs-onegoodtuple`, `main.tex:476-501`)**: There exists a shift tuple
`σ ∈ [r]^d` such that `∑_{Q ∈ Q_σ} opt(Q) ≤ (1 + ε / 4) * opt(R)`. -/
theorem exists_good_secondGridShift {S R : Finset (LpPoint d p)} {cl : LpPoint d p → C}
    {δ ε : ℝ} {pen : LpPoint d p → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hRS : R ⊆ S) (hfn : HasForeignNeighbor S cl) (hδ : 0 ≤ δ)
    (hpen : IsApproxPenalty S cl δ pen) :
    ∃ σ : Fin d → Fin (secondGridSteps d ε),
      (∑ Q ∈ secondGridPart R ε pen σ, penOpt Q cl pen) ≤ (1 + ε / 4) * penOpt R cl pen := by
  classical
  have hpen_pos : ∀ x ∈ R, 0 < pen x := fun x hx => hpen.pos hfn hδ (hRS hx)
  have hpen_nn : ∀ x ∈ S, 0 ≤ pen x := fun x hx => (hpen.pos hfn hδ hx).le
  have hpen_nnR : ∀ x ∈ R, 0 ≤ pen x := fun x hx => hpen_nn x (hRS hx)
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨Fin.elim0, ?_⟩
    by_cases hR : R = ∅
    · subst hR
      simp only [secondGridPart, Finset.image_empty, Finset.sum_empty]
      have hopt_nn : 0 ≤ penOpt (∅ : Finset (LpPoint 0 p)) cl pen :=
        penOpt_nonneg (fun _ h => by cases h)
      have : (0 : ℝ) ≤ 1 + ε / 4 := by linarith
      nlinarith
    · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hR
      have hpart_eq : secondGridPart R ε pen Fin.elim0 = {R} := by
        ext Q
        simp only [secondGridPart, Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨t, ⟨x, _, rfl⟩, rfl⟩
          ext y
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro _
          funext j; exact Fin.elim0 j
        · rintro rfl
          refine ⟨gridCellIdx 0 p _ _ x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩
          ext y
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro _
          funext j; exact Fin.elim0 j
      rw [hpart_eq, Finset.sum_singleton]
      have hopt_nn : 0 ≤ penOpt R cl pen := penOpt_nonneg hpen_nnR
      nlinarith
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    let r := secondGridSteps d ε
    have hr4 : 4 ≤ r := four_le_secondGridSteps hd hε hε1
    obtain ⟨Estar, hEopt_all⟩ := exists_isOptimalPen R cl pen
    obtain ⟨hEsub, hEopt⟩ := isOptimalPen_iff.mp hEopt_all
    let N : (Fin d → Fin r) → Finset (Sym2 (LpPoint d p)) := fun σ =>
      Estar.filter fun e => ¬IsCompatible ε (maxPen R pen) σ e
    have hdouble : (∑ σ : Fin d → Fin r, edgeCost (N σ)) ≤
        (((r ^ d - (r - 1) ^ d : ℕ) : ℝ)) * edgeCost Estar := by
      have hswap : (∑ σ : Fin d → Fin r, ∑ e ∈ N σ, edgeLen e) =
          ∑ e ∈ Estar, ∑ σ ∈ Finset.univ.filter (fun σ : Fin d → Fin r =>
            ¬IsCompatible ε (maxPen R pen) σ e), edgeLen e := by
        simp only [N, Finset.sum_filter]
        rw [Finset.sum_comm]
      simp only [edgeCost_eq_sum]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have hcomp_ge := card_compatibleTuples_ge hε hε1 hpen_pos hEopt_all he
      have hbad_eq : (Finset.univ.filter fun σ : Fin d → Fin r =>
          ¬IsCompatible ε (maxPen R pen) σ e) =
          Finset.univ \ compatibleTuples ε (maxPen R pen) e := by
        ext σ; simp [mem_compatibleTuples_iff]
      rw [hbad_eq, Finset.sum_const, nsmul_eq_mul]
      have hcard_univ : (Finset.univ : Finset (Fin d → Fin r)).card = r ^ d := by
        simp [Fintype.card_pi]
      have hsum_c := Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (compatibleTuples ε (maxPen R pen) e))
      have hbad_le : (Finset.univ \ compatibleTuples ε (maxPen R pen) e).card ≤
          r ^ d - (r - 1) ^ d := by
        have hcomp_ge' : (r - 1) ^ d ≤ (compatibleTuples ε (maxPen R pen) e).card := hcomp_ge
        omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_le) (edgeLen_nonneg e)
    have hne_σ : (Finset.univ : Finset (Fin d → Fin r)).Nonempty :=
      ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
    have hrd_pos : (0 : ℝ) < (r : ℝ) ^ d := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      positivity
    have havg : (∑ σ : Fin d → Fin r, edgeCost (N σ)) ≤
        ∑ _σ : Fin d → Fin r,
          ((((r ^ d - (r - 1) ^ d : ℕ) : ℝ) / (r : ℝ) ^ d) * edgeCost Estar) := by
      rw [Finset.sum_const, Finset.card_univ]
      have hcard_u : Fintype.card (Fin d → Fin r) = r ^ d := by simp [Fintype.card_pi]
      rw [hcard_u, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, mul_div_cancel₀ _ hrd_pos.ne']
      exact hdouble
    obtain ⟨σ, _, hσ_le⟩ := Finset.exists_le_of_sum_le hne_σ havg
    have hfrac_le : (((r ^ d - (r - 1) ^ d : ℕ) : ℝ) / (r : ℝ) ^ d) ≤ ε / 4 := by
      have hpow_le : (r - 1) ^ d ≤ r ^ d := Nat.pow_le_pow_left (by omega) d
      have hcast_sub : ((r ^ d - (r - 1) ^ d : ℕ) : ℝ) = (r : ℝ) ^ d - ((r - 1 : ℕ) : ℝ) ^ d := by
        rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow]
      rw [hcast_sub]
      have hnum := pow_sub_pred_pow_le (r := r) (d := d) (by omega) (by omega)
      have h1 : ((r : ℝ) ^ d - ((r - 1 : ℕ) : ℝ) ^ d) / (r : ℝ) ^ d ≤
          ((d : ℝ) * (r : ℝ) ^ (d - 1)) / (r : ℝ) ^ d :=
        div_le_div_of_nonneg_right hnum hrd_pos.le
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have hpow_eq : (r : ℝ) ^ d = (r : ℝ) ^ (d - 1) * (r : ℝ) := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      have h2 : ((d : ℝ) * (r : ℝ) ^ (d - 1)) / (r : ℝ) ^ d = (d : ℝ) / (r : ℝ) := by
        rw [hpow_eq]
        field_simp [hr_pos.ne']
      have hr_ge : 4 * (d : ℝ) / ε ≤ (r : ℝ) := Nat.le_ceil (4 * (d : ℝ) / ε)
      have h3 : (d : ℝ) / (r : ℝ) ≤ ε / 4 := by
        rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 4)]
        have hmul := (div_le_iff₀ hε).mp hr_ge
        linarith
      linarith
    have hN_bound_edge : edgeCost (N σ) ≤ (ε / 4) * edgeCost Estar :=
      hσ_le.trans (mul_le_mul_of_nonneg_right hfrac_le (edgeCost_nonneg Estar))
    refine ⟨σ, ?_⟩
    obtain ⟨hdisj, hcover, _⟩ := secondGridPart_properties hε hε1 hpen_pos σ
    have hdrop_eq : (secondGridPart R ε pen σ).biUnion (fun Q => Estar ∩ edgeSet Q cl) =
        Estar \ N σ := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨Q, hQ, heE, heEQ⟩
        refine ⟨heE, fun heN => ?_⟩
        have hnotc : ¬IsCompatible ε (maxPen R pen) σ e := (Finset.mem_filter.mp heN).2
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet_iff] at heEQ
          rw [isCompatible_mk_iff] at hnotc
          simp only [secondGridPart, Finset.mem_image] at hQ
          obtain ⟨t, _, rfl⟩ := hQ
          have hx_idx := (Finset.mem_filter.mp heEQ.1).2
          have hy_idx := (Finset.mem_filter.mp heEQ.2.1).2
          exact hnotc (hx_idx.trans hy_idx.symm)
      · rintro ⟨heE, hnotN⟩
        have hcomp : IsCompatible ε (maxPen R pen) σ e := by
          by_contra hnc
          exact hnotN (Finset.mem_filter.mpr ⟨heE, hnc⟩)
        have heER := hEsub heE
        induction e using Sym2.ind with
        | _ x y =>
          rw [mem_edgeSet_iff] at heER
          rw [isCompatible_mk_iff] at hcomp
          let idx (z : LpPoint d p) : Fin d → ℤ :=
            gridCellIdx d p (secondGridCellSize d ε (maxPen R pen))
              (secondGridOffset d ε (maxPen R pen) σ) z
          let Q := R.filter fun z => idx z = idx x
          refine ⟨Q, ?_, heE, mem_edgeSet_iff.mpr ⟨Finset.mem_filter.mpr ⟨heER.1, rfl⟩,
            Finset.mem_filter.mpr ⟨heER.2.1, hcomp.symm⟩, heER.2.2⟩⟩
          simp only [secondGridPart, Finset.mem_image]
          exact ⟨idx x, ⟨x, heER.1, rfl⟩, rfl⟩
    have hsum_opt_le : (∑ Q ∈ secondGridPart R ε pen σ, penOpt Q cl pen) ≤
        penCost R pen (Estar \ N σ) := by
      calc (∑ Q ∈ secondGridPart R ε pen σ, penOpt Q cl pen)
          ≤ ∑ Q ∈ secondGridPart R ε pen σ, penCost Q pen (Estar ∩ edgeSet Q cl) :=
            Finset.sum_le_sum fun Q _ => penOpt_le Finset.inter_subset_right
        _ = penCost R pen ((secondGridPart R ε pen σ).biUnion fun Q => Estar ∩ edgeSet Q cl) :=
            (penCost_biUnion_of_partition hdisj hcover fun Q _ => Finset.inter_subset_right).symm
        _ = penCost R pen (Estar \ N σ) := by rw [hdrop_eq]
    let pen' (x : LpPoint d p) : ℝ := if x ∈ R then pen x else 0
    have hpen'_nn : ∀ x, 0 ≤ pen' x := fun x => by
      simp only [pen']
      split_ifs with hx
      · exact hpen_nnR x hx
      · exact le_rfl
    have hpenCost_eq : ∀ E, penCost R pen E = penCost R pen' E := fun E => by
      simp only [penCost_eq_edgeCost_add_sum]
      congr 1
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [pen', (Finset.mem_sdiff.mp hx).1]
    have hN_sub_E : N σ ⊆ Estar := Finset.filter_subset _ _
    have hN_sub_ER : N σ ⊆ edgeSet R cl := hN_sub_E.trans hEsub
    have hN_sub_ES : N σ ⊆ edgeSet S cl := hN_sub_ER.trans (edgeSet_mono hRS)
    have hsdiff_bound : penCost R pen (Estar \ N σ) ≤
        penCost R pen Estar - edgeCost (N σ) + ∑ x ∈ endpoints (N σ), pen x := by
      have h1 := penCost_sdiff_le (R := R) (pen := pen') hN_sub_E hpen'_nn
      rw [← hpenCost_eq, ← hpenCost_eq] at h1
      have hsum_eq : ∑ x ∈ endpoints (N σ), pen' x = ∑ x ∈ endpoints (N σ), pen x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxR : x ∈ R := endpoints_subset_of_subset_edgeSet hN_sub_ER hx
        simp [pen', hxR]
      rwa [hsum_eq] at h1
    have hN_pen_le : ∑ x ∈ endpoints (N σ), pen x ≤ 2 * edgeCost (N σ) :=
      sum_pen_endpoints_le_two_mul_edgeCost hpen hpen_nn hN_sub_ES
    have hedge_le_cost : edgeCost Estar ≤ penCost R pen Estar := by
      rw [penCost_eq_edgeCost_add_sum]
      have hnn : 0 ≤ ∑ x ∈ R \ endpoints Estar, pen x :=
        Finset.sum_nonneg fun x hx => hpen_nnR x (Finset.mem_sdiff.mp hx).1
      linarith
    have hmul : (ε / 4) * edgeCost Estar ≤ (ε / 4) * penCost R pen Estar :=
      mul_le_mul_of_nonneg_left hedge_le_cost (by positivity)
    rw [← hEopt]
    linarith

end SecondReductionMath

/-! ### `O(d · |R|)` multi-coordinate bucket refinement and Lemma 9 (`lem-second`) -/

section SecondReductionAlgo

variable {d n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}

/-- Explicit `O_{d,ε}(1)` time constant for Lemma 9 (`lem-second`, `main.tex:444-447`). -/
public noncomputable def secondReductionConst (d : ℕ) (ε : ℝ) (C_sub : ℕ) : ℕ :=
  (secondGridSteps d ε) ^ d * (7 * d + C_sub + 12) + 1

/-- **Algorithm for Lemma 9 (`lem-second`, `main.tex:444-447`)**: given a valid `SortedSubset` `sub`
representing `R ⊆ S` with `Δ_R ≤ (3/ε)^{⌈3/ε⌉}` and an `O_ε(|Q|)`-time `(1 + ε/5)`-approximation
oracle `subAlgo` for subsets `Q` with bounded bounding box `W_Q`, tries all `r^d` shift tuples
`σ ∈ [r]^d` and returns the minimum-cost solution in `O_{d,ε}(|R|)` time. -/
public noncomputable def secondReductionAlgo (I : IndexedPointSet d p C) (hn : I.size = n)
    (pen : LpPoint d p → ℝ) (ε : ℝ) (sub : SortedSubset d n) (hsz : sub.pts.size = sub.size)
    (subAlgo : ∀ (Q : SortedSubset d n), TimeM ℕ (List (Fin Q.size × Fin Q.size))) :
    TimeM ℕ (List (Fin sub.size × Fin sub.size)) := do
  if h0 : sub.size = 0 then
    pure []
  else
    let hm : 0 < sub.size := Nat.pos_of_ne_zero h0
    let r := secondGridSteps d ε
    if hr : d ≠ 0 ∧ r = 0 then
      pure []
    else
      TimeM.tick sub.size
      let φmax := maxPen (sub.toFinset I hn) pen
      let w := secondGridCellSize d ε φmax
      let tryTuple (σ : Fin d → Fin r) :
          TimeM ℕ (List (Fin sub.size × Fin sub.size) × ℝ) := do
        let coordKey (j : Fin d) (u : Fin sub.size) : ℤ :=
          gridCellIdx1D w (secondGridOffset d ε φmax σ j) (localPt I hn sub hsz u j)
        let (k, grpArr) ← refineByCoords sub.byCoord coordKey
        if hk0 : k = 0 then
          let cost ← evalLocalPenCost I hn pen sub hsz []
          pure ([], cost)
        else
          let grpFn : Fin sub.size → Fin k := fun u =>
            if hlt : grpArr.getD u.1 0 < k then ⟨grpArr.getD u.1 0, hlt⟩
            else ⟨0, Nat.pos_of_ne_zero hk0⟩
          let (locParts, globParts) ← partitionWithLocalView sub hsz k grpFn
          let edges ← solveBuckets hm locParts globParts subAlgo
          let cost ← evalLocalPenCost I hn pen sub hsz edges
          pure (edges, cost)
      let tuples : List (Fin d → Fin r) := (Finset.univ : Finset (Fin d → Fin r)).toList
      have hne : tuples ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp only [tuples, Finset.length_toList, Finset.card_univ, Fintype.card_pi,
          Fintype.card_fin, Finset.prod_const, List.length_nil] at hlen
        by_cases hd0 : d = 0
        · subst hd0; simp at hlen
        · have hr0 : r ≠ 0 := fun h' => hr ⟨hd0, h'⟩
          exact pow_ne_zero d hr0 hlen
      let best ← pickMinCandidate tryTuple tuples hne
      pure best.1

/-- **Lemma 9 (`lem-second`, `main.tex:444-447`)**: Suppose for every valid nonempty `SortedSubset`
`Q` of `S` satisfying `W_Q ≤ 2 ⌈4d/ε⌉ (3/ε)^{⌈3/ε⌉} · min_{p ∈ Q} pen(p)`, `subAlgo` computes in
`≤ C_sub · |Q|` time a `(1 + ε/5)`-approximation solution for `Prob(Q)` (returning at most `|Q|`
duplicate-free edges). Then for every valid `SortedSubset` `R` of `S` satisfying
`Δ_R ≤ (3/ε)^{⌈3/ε⌉}`, `secondReductionAlgo` computes in `O_{d,ε}(|R|)` time a
`(1 + ε/2)`-approximation solution for `Prob(R)` (returning at most `|R|` duplicate-free edges). -/
theorem secondReductionAlgo_spec (I : IndexedPointSet d p C) (hn : I.size = n)
    {δ ε : ℝ} {pen : LpPoint d p → ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfn : HasForeignNeighbor I.toFinset I.cl) (hδ : 0 ≤ δ)
    (hpen : IsApproxPenalty I.toFinset I.cl δ pen)
    (sub : SortedSubset d n) (hsub : IsValidSortedSubset I hn pen sub)
    (hratio : phiRatio (sub.toFinset I hn) pen ≤ (3 / ε) ^ firstGridWidth ε)
    (subAlgo : ∀ (Q : SortedSubset d n), TimeM ℕ (List (Fin Q.size × Fin Q.size)))
    (C_sub : ℕ)
    (hsub_ok : ∀ (Q : SortedSubset d n) (hQ : IsValidSortedSubset I hn pen Q),
      0 < Q.size →
      boxSide (Q.toFinset I hn) ≤
        2 * (secondGridSteps d ε : ℝ) * (3 / ε) ^ firstGridWidth ε *
          minPen (Q.toFinset I hn) pen →
      let r := subAlgo Q
      r.time ≤ C_sub * Q.size ∧
      r.ret.length ≤ Q.size ∧
      IsNodupLocalEdges r.ret ∧
      edgesOfLocalList I hn Q hQ.size_eq r.ret ⊆ edgeSet (Q.toFinset I hn) I.cl ∧
      penCost (Q.toFinset I hn) pen (edgesOfLocalList I hn Q hQ.size_eq r.ret) ≤
        (1 + ε / 5) * penOpt (Q.toFinset I hn) I.cl pen) :
    let res := secondReductionAlgo I hn pen ε sub hsub.size_eq subAlgo
    res.time ≤ secondReductionConst d ε C_sub * sub.size ∧
    res.ret.length ≤ sub.size ∧
    IsNodupLocalEdges res.ret ∧
    edgesOfLocalList I hn sub hsub.size_eq res.ret ⊆ edgeSet (sub.toFinset I hn) I.cl ∧
    penCost (sub.toFinset I hn) pen (edgesOfLocalList I hn sub hsub.size_eq res.ret) ≤
      (1 + ε / 2) * penOpt (sub.toFinset I hn) I.cl pen := by
  classical
  let R := sub.toFinset I hn
  have hRS : R ⊆ I.toFinset := sub.toFinset_subset I hn
  have hpen_pos : ∀ x ∈ R, 0 < pen x := fun x hx => hpen.pos hfn hδ (hRS hx)
  let r := secondGridSteps d ε
  have hnot_hr : ¬(d ≠ 0 ∧ r = 0) := by
    rintro ⟨hd0, hr0⟩
    have hr4 := four_le_secondGridSteps (Nat.pos_of_ne_zero hd0) hε hε1
    omega
  by_cases h0 : sub.size = 0
  · have hR_empty : R = ∅ := by
      rw [← Finset.card_eq_zero]
      simpa [R, hsub.card_toFinset] using h0
    have hres0 : secondReductionAlgo I hn pen ε sub hsub.size_eq subAlgo = pure [] := by
      simp [secondReductionAlgo, h0]
    rw [hres0]
    refine ⟨by simp, by simp, by simp [isNodupLocalEdges_iff],
      by simp [TimeM.ret_pure, edgesOfLocalList_nil], ?_⟩
    change penCost R pen (edgesOfLocalList I hn sub hsub.size_eq []) ≤
      (1 + ε / 2) * penOpt R I.cl pen
    rw [hR_empty]
    have hopt_nn : 0 ≤ penOpt (∅ : Finset (LpPoint d p)) I.cl pen :=
      penOpt_nonneg (fun _ h => by cases h)
    have hcost_zero : penCost (∅ : Finset (LpPoint d p)) pen
        (edgesOfLocalList I hn sub hsub.size_eq []) = 0 := by
      simp [edgesOfLocalList_nil, penCost_eq_edgeCost_add_sum]
    rw [hcost_zero]
    have : (0 : ℝ) ≤ 1 + ε / 2 := by linarith
    nlinarith
  · have hm : 0 < sub.size := Nat.pos_of_ne_zero h0
    have hRne : R.Nonempty := by
      rw [← Finset.card_pos]
      simpa [R, hsub.card_toFinset] using hm
    let φmax := maxPen R pen
    let w := secondGridCellSize d ε φmax
    have hφmax_pos : 0 < φmax := by
      obtain ⟨x₀, hx₀⟩ := hRne
      exact (hpen_pos x₀ hx₀).trans_le (le_maxPen hx₀)
    have hminR_pos : 0 < minPen R pen := by
      obtain ⟨xmin, hxmin, heq⟩ := exists_eq_minPen hRne pen
      rw [← heq]; exact hpen_pos xmin hxmin
    let tryTuple (σ : Fin d → Fin r) :
        TimeM ℕ (List (Fin sub.size × Fin sub.size) × ℝ) := do
      let coordKey (j : Fin d) (u : Fin sub.size) : ℤ :=
        gridCellIdx1D w (secondGridOffset d ε φmax σ j) (localPt I hn sub hsub.size_eq u j)
      let (k, grpArr) ← refineByCoords sub.byCoord coordKey
      if hk0 : k = 0 then
        let cost ← evalLocalPenCost I hn pen sub hsub.size_eq []
        pure ([], cost)
      else
        let grpFn : Fin sub.size → Fin k := fun u =>
          if hlt : grpArr.getD u.1 0 < k then ⟨grpArr.getD u.1 0, hlt⟩
          else ⟨0, Nat.pos_of_ne_zero hk0⟩
        let (locParts, globParts) ← partitionWithLocalView sub hsub.size_eq k grpFn
        let edges ← solveBuckets hm locParts globParts subAlgo
        let cost ← evalLocalPenCost I hn pen sub hsub.size_eq edges
        pure (edges, cost)
    have htuple : ∀ σ : Fin d → Fin r,
        let res := tryTuple σ
        res.time ≤ (7 * d + C_sub + 11) * sub.size ∧
        res.ret.1.length ≤ sub.size ∧
        IsNodupLocalEdges res.ret.1 ∧
        edgesOfLocalList I hn sub hsub.size_eq res.ret.1 ⊆ edgeSet R I.cl ∧
        res.ret.2 = penCost R pen (edgesOfLocalList I hn sub hsub.size_eq res.ret.1) ∧
        res.ret.2 ≤ (1 + ε / 5) * ∑ Q ∈ secondGridPart R ε pen σ, penOpt Q I.cl pen := by
      intro σ
      let coordKey (j : Fin d) (u : Fin sub.size) : ℤ :=
        gridCellIdx1D w (secondGridOffset d ε φmax σ j) (localPt I hn sub hsub.size_eq u j)
      have hmono_coord : ∀ j : Fin d,
          (sub.byCoord j).Pairwise fun a b => coordKey j a ≤ coordKey j b := by
        intro j
        have hd : 0 < d := Nat.pos_of_ne_zero (fun hd0 => by subst hd0; exact Fin.elim0 j)
        have hr4 : 4 ≤ r := four_le_secondGridSteps hd hε hε1
        have hw_pos : 0 < w := by
          unfold w secondGridCellSize
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
          positivity
        refine (hsub.byCoord_sorted j).imp fun {a b} hab => ?_
        simp only [coordKey, gridCellIdx1D_eq_floor, localPt_eq]
        exact Int.floor_mono (div_le_div_of_nonneg_right (by linarith) hw_pos.le)
      have href := refineByCoords_spec hm sub.byCoord coordKey hsub.byCoord_perm hmono_coord
      let k := (refineByCoords sub.byCoord coordKey).ret.1
      let grpArr := (refineByCoords sub.byCoord coordKey).ret.2
      have hk_pos : 0 < k := href.2.1
      have hk_ne : k ≠ 0 := by omega
      have hk_le : k ≤ sub.size := href.2.2.1
      have hgrp_sz : grpArr.size = sub.size := refineByCoords_size sub.byCoord coordKey
      have hgrp_lt : ∀ u : Fin sub.size, grpArr[u.1]'(by omega) < k := href.2.2.2.1
      have hgrp_iff : ∀ u v : Fin sub.size,
          grpArr[u.1]'(by omega) = grpArr[v.1]'(by omega) ↔
            ∀ j : Fin d, coordKey j u = coordKey j v := href.2.2.2.2
      let grpFn : Fin sub.size → Fin k := fun u =>
        if hlt : grpArr.getD u.1 0 < k then ⟨grpArr.getD u.1 0, hlt⟩
        else ⟨0, Nat.pos_of_ne_zero hk_ne⟩
      have hgrpFn_val : ∀ u : Fin sub.size, (grpFn u).1 = grpArr[u.1]'(by omega) := fun u => by
        have hget : grpArr.getD u.1 0 = grpArr[u.1]'(by omega) := by simp [Array.getD, hgrp_sz]
        have hlt : grpArr.getD u.1 0 < k := by rw [hget]; exact hgrp_lt u
        simp only [grpFn, dite_eq_left hlt, hget]
      have hgrpFn_iff : ∀ u v : Fin sub.size,
          grpFn u = grpFn v ↔
            gridCellIdx d p w (secondGridOffset d ε φmax σ) (localPt I hn sub hsub.size_eq u) =
            gridCellIdx d p w (secondGridOffset d ε φmax σ) (localPt I hn sub hsub.size_eq v) := by
        intro u v
        rw [Fin.ext_iff, hgrpFn_val u, hgrpFn_val v, hgrp_iff u v, funext_iff]
        refine forall_congr' fun j => ?_
        rw [gridCellIdx_apply, gridCellIdx_apply]
      let partRes := partitionWithLocalView sub hsub.size_eq k grpFn
      have hpart := partitionWithLocalView_spec I hn pen sub hsub k grpFn
      let globOf (b : Fin k) : SortedSubset d n :=
        partRes.ret.2[b.1]'(by rw [partitionWithLocalView_size_snd]; exact b.2)
      have hvalid_b : ∀ b : Fin k, IsValidSortedSubset I hn pen (globOf b) := fun b =>
        (hpart.2.1 b).choose
      have hmem_b : ∀ b : Fin k, ∀ x : LpPoint d p, x ∈ (globOf b).toFinset I hn ↔
          ∃ u : Fin sub.size, grpFn u = b ∧ localPt I hn sub hsub.size_eq u = x := fun b => by
        obtain ⟨_, _, _, _, _, hm'⟩ := hpart.2.1 b
        exact hm'
      have hbucket_mem_part : ∀ b : Fin k,
          (globOf b).size ≠ 0 → (globOf b).toFinset I hn ∈ secondGridPart R ε pen σ := by
        intro b hne_b
        have hpos_b : 0 < (globOf b).size := Nat.pos_of_ne_zero hne_b
        let u0 : Fin (globOf b).size := ⟨0, hpos_b⟩
        have hx0_mem : localPt I hn (globOf b) (hvalid_b b).size_eq u0 ∈ (globOf b).toFinset I hn :=
          localPt_mem_toFinset (hvalid_b b) u0
        obtain ⟨i0, hgi0, _⟩ := (hmem_b b _).mp hx0_mem
        let idx (x : LpPoint d p) : Fin d → ℤ :=
          gridCellIdx d p w (secondGridOffset d ε φmax σ) x
        have hset_eq : (globOf b).toFinset I hn =
            R.filter fun x => idx x = idx (localPt I hn sub hsub.size_eq i0) := by
          ext x
          rw [hmem_b b x, Finset.mem_filter, show R = sub.toFinset I hn from rfl,
            hsub.mem_toFinset_iff]
          constructor
          · rintro ⟨u, hgu, rfl⟩
            refine ⟨⟨u, (localPt_eq hsub.size_eq u).symm⟩, ?_⟩
            exact (hgrpFn_iff u i0).mp (hgu.trans hgi0.symm)
          · rintro ⟨⟨u, rfl⟩, hidx⟩
            refine ⟨u, ?_, localPt_eq hsub.size_eq u⟩
            have hidx' : idx (localPt I hn sub hsub.size_eq u) =
                idx (localPt I hn sub hsub.size_eq i0) := by
              simpa only [localPt_eq] using hidx
            exact ((hgrpFn_iff u i0).mpr hidx').trans hgi0
        rw [hset_eq]
        simp only [secondGridPart, Finset.mem_image]
        exact ⟨idx (localPt I hn sub hsub.size_eq i0),
          ⟨localPt I hn sub hsub.size_eq i0, localPt_mem_toFinset hsub i0, rfl⟩,
          rfl⟩
      have hprop := secondGridPart_properties hε hε1 hpen_pos σ
      have hbox_bound : ∀ Q ∈ secondGridPart R ε pen σ,
          boxSide Q ≤ 2 * (r : ℝ) * (3 / ε) ^ firstGridWidth ε * minPen Q pen := by
        intro Q hQ
        obtain ⟨hQne, hQsub, hbox_le⟩ := hprop.2.2 Q hQ
        have hmin_le : minPen R pen ≤ minPen Q pen := minPen_le_minPen_of_subset hQsub hQne pen
        have hmax_le : maxPen R pen ≤ (3 / ε) ^ firstGridWidth ε * minPen R pen := by
          rw [phiRatio_eq_div] at hratio
          exact (div_le_iff₀ hminR_pos).mp hratio
        have h3e_nn : (0 : ℝ) ≤ (3 / ε) ^ firstGridWidth ε := by positivity
        have hr_nn : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
        calc boxSide Q ≤ 2 * (r : ℝ) * maxPen R pen := hbox_le
          _ ≤ 2 * (r : ℝ) * ((3 / ε) ^ firstGridWidth ε * minPen R pen) :=
              mul_le_mul_of_nonneg_left hmax_le hr_nn
          _ ≤ 2 * (r : ℝ) * ((3 / ε) ^ firstGridWidth ε * minPen Q pen) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_le h3e_nn) hr_nn
          _ = 2 * (r : ℝ) * (3 / ε) ^ firstGridWidth ε * minPen Q pen := by ring
      have hsub_ok' : ∀ b : Fin k, (globOf b).size ≠ 0 →
          ∀ hv : IsValidSortedSubset I hn pen (globOf b),
          let resB := subAlgo (globOf b)
          resB.time ≤ C_sub * (globOf b).size ∧
          resB.ret.length ≤ (globOf b).size ∧
          IsNodupLocalEdges resB.ret ∧
          edgesOfLocalList I hn (globOf b) hv.size_eq resB.ret ⊆
            edgeSet ((globOf b).toFinset I hn) I.cl := by
        intro b hne_b hv
        have hmem_p := hbucket_mem_part b hne_b
        have hok := hsub_ok (globOf b) hv (Nat.pos_of_ne_zero hne_b) (hbox_bound _ hmem_p)
        exact ⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1⟩
      have hsolve := solveBuckets_spec I hn pen sub hsub hm k grpFn subAlgo C_sub hsub_ok'
      let edges := (solveBuckets hm partRes.ret.1 partRes.ret.2 subAlgo).ret
      have heval := evalLocalPenCost_spec I hn pen sub hsub edges hsolve.2.2.1
      have htry_ret : (tryTuple σ).ret =
          (edges, (evalLocalPenCost I hn pen sub hsub.size_eq edges).ret) := by
        simp only [tryTuple, TimeM.ret_bind]
        change (if hk0 : k = 0 then _ else _ :
          TimeM ℕ (List (Fin sub.size × Fin sub.size) × ℝ)).ret = _
        rw [dite_eq_right hk_ne]
        rfl
      have htry_time : (tryTuple σ).time =
          (refineByCoords sub.byCoord coordKey).time +
          partRes.time +
          (solveBuckets hm partRes.ret.1 partRes.ret.2 subAlgo).time +
          (evalLocalPenCost I hn pen sub hsub.size_eq edges).time := by
        simp only [tryTuple, TimeM.time_bind]
        change (refineByCoords sub.byCoord coordKey).time +
          (if hk0 : k = 0 then _ else _ :
            TimeM ℕ (List (Fin sub.size × Fin sub.size) × ℝ)).time = _
        rw [dite_eq_right hk_ne]
        simp only [TimeM.time_bind, TimeM.time_pure, add_zero, partRes, edges, grpFn, k, grpArr,
          coordKey]
        omega
      let edgeBucket (b : Fin k) : Finset (Sym2 (LpPoint d p)) :=
        if (globOf b).size = 0 then ∅
        else edgesOfLocalList I hn (globOf b) (hvalid_b b).size_eq (subAlgo (globOf b)).ret
      have hedges_biUnion : edgesOfLocalList I hn sub hsub.size_eq edges =
          Finset.univ.biUnion edgeBucket := by
        ext e
        rw [hsolve.2.2.2 e, Finset.mem_biUnion]
        constructor
        · rintro ⟨b, h0b, hv, he⟩
          refine ⟨b, Finset.mem_univ b, ?_⟩
          change e ∈ if (globOf b).size = 0 then ∅ else
            edgesOfLocalList I hn (globOf b) (hvalid_b b).size_eq (subAlgo (globOf b)).ret
          rw [ite_eq_right h0b]
          exact he
        · rintro ⟨b, _, he⟩
          by_cases h0b : (globOf b).size = 0
          · simp [edgeBucket, h0b] at he
          · simp only [edgeBucket, ite_eq_right h0b] at he
            exact ⟨b, h0b, hvalid_b b, he⟩
      have hedges_sub : edgesOfLocalList I hn sub hsub.size_eq edges ⊆ edgeSet R I.cl := by
        rw [hedges_biUnion]
        intro e he
        rw [Finset.mem_biUnion] at he
        obtain ⟨b, _, heb⟩ := he
        by_cases h0b : (globOf b).size = 0
        · simp [edgeBucket, h0b] at heb
        · simp only [edgeBucket, ite_eq_right h0b] at heb
          have h1 := (hsub_ok' b h0b (hvalid_b b)).2.2.2 heb
          have hsub_R : (globOf b).toFinset I hn ⊆ R := (hprop.2.2 _ (hbucket_mem_part b h0b)).2.1
          exact edgeSet_mono hsub_R h1
      have hdisj_k : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
          (fun b => (globOf b).toFinset I hn) := by
        intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        obtain ⟨u₁, hg₁, hu₁⟩ := (hmem_b b₁ x).mp hx₁
        obtain ⟨u₂, hg₂, hu₂⟩ := (hmem_b b₂ x).mp hx₂
        have hu_eq : u₁ = u₂ := localPt_injective hsub (hu₁.trans hu₂.symm)
        rw [hu_eq] at hg₁
        exact hne (hg₁.symm.trans hg₂)
      have hcover_k : (Finset.univ : Finset (Fin k)).biUnion (fun b => (globOf b).toFinset I hn) =
          R := by
        ext x
        rw [Finset.mem_biUnion, show R = sub.toFinset I hn from rfl, hsub.mem_toFinset_iff]
        constructor
        · rintro ⟨b, _, hx⟩
          obtain ⟨u, _, hu⟩ := (hmem_b b x).mp hx
          exact ⟨u, (localPt_eq hsub.size_eq u).symm.trans hu⟩
        · rintro ⟨u, rfl⟩
          exact ⟨grpFn u, Finset.mem_univ _,
            (hmem_b (grpFn u) _).mpr ⟨u, rfl, localPt_eq hsub.size_eq u⟩⟩
      have hcost_tuple : penCost R pen (edgesOfLocalList I hn sub hsub.size_eq edges) ≤
          (1 + ε / 5) * ∑ Q ∈ secondGridPart R ε pen σ, penOpt Q I.cl pen := by
        rw [hedges_biUnion, penCost_biUnion_of_partition hdisj_k hcover_k]
        · have hle_sum : ∑ b : Fin k, penCost ((globOf b).toFinset I hn) pen (edgeBucket b) ≤
              ∑ b : Fin k, (1 + ε / 5) * penOpt ((globOf b).toFinset I hn) I.cl pen := by
            refine Finset.sum_le_sum fun b _ => ?_
            by_cases h0b : (globOf b).size = 0
            · have hB_empty : (globOf b).toFinset I hn = ∅ := by
                rw [← Finset.card_eq_zero, (hvalid_b b).card_toFinset, h0b]
              simp only [edgeBucket, ite_eq_left h0b, hB_empty]
              have h1 : penCost (∅ : Finset (LpPoint d p)) pen ∅ = 0 := by
                simp [penCost_eq_edgeCost_add_sum, edgeCost_empty]
              have h2 : 0 ≤ penOpt (∅ : Finset (LpPoint d p)) I.cl pen :=
                penOpt_nonneg (fun _ h => by cases h)
              rw [h1]
              have : (0 : ℝ) ≤ 1 + ε / 5 := by linarith
              nlinarith
            · simp only [edgeBucket, ite_eq_right h0b]
              have hmem_p := hbucket_mem_part b h0b
              exact (hsub_ok (globOf b) (hvalid_b b) (Nat.pos_of_ne_zero h0b)
                (hbox_bound _ hmem_p)).2.2.2.2
          rw [← Finset.mul_sum] at hle_sum
          have hsum_opt_eq : (∑ b : Fin k, penOpt ((globOf b).toFinset I hn) I.cl pen) =
              ∑ Q ∈ secondGridPart R ε pen σ, penOpt Q I.cl pen := by
            let active : Finset (Fin k) := Finset.univ.filter fun b => (globOf b).size ≠ 0
            have hsum_active : (∑ b : Fin k, penOpt ((globOf b).toFinset I hn) I.cl pen) =
                ∑ b ∈ active, penOpt ((globOf b).toFinset I hn) I.cl pen := by
              rw [← Finset.sum_subset (Finset.subset_univ active)]
              intro b _ hb
              simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
              have hB_empty : (globOf b).toFinset I hn = ∅ := by
                rw [← Finset.card_eq_zero, (hvalid_b b).card_toFinset, hb]
              rw [hB_empty]
              apply le_antisymm
              · have h1 := penOpt_le (R := (∅ : Finset (LpPoint d p))) (cl := I.cl) (pen := pen)
                  (E := ∅) (Finset.empty_subset _)
                simpa [penCost_eq_edgeCost_add_sum, edgeCost_empty] using h1
              · exact penOpt_nonneg (fun _ h => by cases h)
            rw [hsum_active]
            refine Finset.sum_bij (fun b _ => (globOf b).toFinset I hn)
              (fun b hb => hbucket_mem_part b (Finset.mem_filter.mp hb).2)
              (fun b₁ hb₁ b₂ hb₂ heq => by
                have hne₁ : ((globOf b₁).toFinset I hn).Nonempty := by
                  rw [← Finset.card_pos, (hvalid_b b₁).card_toFinset]
                  exact Nat.pos_of_ne_zero (Finset.mem_filter.mp hb₁).2
                by_contra hne_b
                have hd := hdisj_k (Finset.mem_univ b₁) (Finset.mem_univ b₂) hne_b
                obtain ⟨x, hx⟩ := hne₁
                have hx₂ : x ∈ (globOf b₂).toFinset I hn := by rw [← heq]; exact hx
                exact Finset.disjoint_left.mp hd hx hx₂)
              (fun Q hQ => by
                obtain ⟨hQne, hQsub, _⟩ := hprop.2.2 Q hQ
                obtain ⟨x, hxQ⟩ := hQne
                have hxR : x ∈ sub.toFinset I hn := hQsub hxQ
                obtain ⟨u, rfl⟩ := (hsub.mem_toFinset_iff x).mp hxR
                let b := grpFn u
                have hxB : localPt I hn sub hsub.size_eq u ∈ (globOf b).toFinset I hn :=
                  (hmem_b b _).mpr ⟨u, rfl, rfl⟩
                have hBne : (globOf b).size ≠ 0 := by
                  have hpos : 0 < ((globOf b).toFinset I hn).card := Finset.card_pos.mpr ⟨_, hxB⟩
                  rw [(hvalid_b b).card_toFinset] at hpos
                  omega
                refine ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hBne⟩, ?_⟩
                have hB_in : (globOf b).toFinset I hn ∈ secondGridPart R ε pen σ :=
                  hbucket_mem_part b hBne
                by_contra hneQ
                rw [localPt_eq] at hxB
                exact Finset.disjoint_left.mp (hprop.1 hB_in hQ hneQ) hxB hxQ)
              (fun _ _ => rfl)
          rw [← hsum_opt_eq]
          exact hle_sum
        · intro b _
          by_cases h0b : (globOf b).size = 0
          · simp [edgeBucket, h0b]
          · simp only [edgeBucket, ite_eq_right h0b]
            exact (hsub_ok' b h0b (hvalid_b b)).2.2.2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htry_time]
        have h1 : (refineByCoords sub.byCoord coordKey).time ≤ 4 * d * sub.size := href.1
        have h2 : partRes.time = (d + 2) * (k + sub.size) + k * (d + 1) + 2 * sub.size := hpart.1
        have h3 : (solveBuckets hm partRes.ret.1 partRes.ret.2 subAlgo).time ≤
            (C_sub + 1) * sub.size := hsolve.1
        have h4 : (evalLocalPenCost I hn pen sub hsub.size_eq edges).time =
            edges.length + sub.size := heval.1
        have h5 : edges.length ≤ sub.size := hsolve.2.1
        have hpart_le : (d + 2) * (k + sub.size) + k * (d + 1) + 2 * sub.size ≤
            (3 * d + 7) * sub.size := by
          have ha : (d + 2) * (k + sub.size) ≤ (d + 2) * (2 * sub.size) :=
            Nat.mul_le_mul_left _ (by omega)
          have hb : k * (d + 1) ≤ sub.size * (d + 1) := Nat.mul_le_mul_right _ hk_le
          have hc : (d + 2) * (2 * sub.size) + sub.size * (d + 1) + 2 * sub.size =
              (3 * d + 7) * sub.size := by ring
          omega
        have hsum_c : 4 * d * sub.size + (3 * d + 7) * sub.size + (C_sub + 1) * sub.size +
            2 * sub.size = (7 * d + C_sub + 10) * sub.size := by ring
        have hle_c : (7 * d + C_sub + 10) * sub.size ≤ (7 * d + C_sub + 11) * sub.size :=
          Nat.mul_le_mul_right sub.size (by omega)
        omega
      · rw [htry_ret]; exact hsolve.2.1
      · rw [htry_ret]; exact hsolve.2.2.1
      · rw [htry_ret]; exact hedges_sub
      · rw [htry_ret]; exact heval.2
      · rw [htry_ret]; simpa [heval.2] using hcost_tuple
    let tuples : List (Fin d → Fin r) := (Finset.univ : Finset (Fin d → Fin r)).toList
    have hne_t : tuples ≠ [] := by
      intro h
      have hlen := congrArg List.length h
      simp only [tuples, Finset.length_toList, Finset.card_univ, Fintype.card_pi,
        Fintype.card_fin, Finset.prod_const, List.length_nil] at hlen
      by_cases hd0 : d = 0
      · subst hd0; simp at hlen
      · have hr0 : r ≠ 0 := fun h' => hnot_hr ⟨hd0, h'⟩
        exact pow_ne_zero d hr0 hlen
    have hpick := pickMinCandidate_spec tryTuple tuples hne_t ((7 * d + C_sub + 11) * sub.size)
      (fun σ _ => (htuple σ).1)
    obtain ⟨σ_best, _, hσ_best_eq⟩ := hpick.2.1
    obtain ⟨σ_good, hσ_good⟩ := exists_good_secondGridShift hε hε1 hRS hfn hδ hpen
    have hres_eq : secondReductionAlgo I hn pen ε sub hsub.size_eq subAlgo =
        (do
          TimeM.tick sub.size
          let best ← pickMinCandidate tryTuple tuples hne_t
          pure best.1) := by
      unfold secondReductionAlgo
      rw [dite_eq_right h0]
      change (if hr : d ≠ 0 ∧ r = 0 then pure [] else do
        TimeM.tick sub.size
        let best ← pickMinCandidate tryTuple tuples hne_t
        pure best.1) = _
      rw [dite_eq_right hnot_hr]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hres_eq, TimeM.time_bind, TimeM.time_tick, TimeM.time_bind, TimeM.time_pure, add_zero]
      have hlen_t : tuples.length = r ^ d := by
        simp [tuples, Fintype.card_pi]
      have ht := hpick.1
      rw [hlen_t] at ht
      have h1 : (7 * d + C_sub + 11) * sub.size + 1 ≤ (7 * d + C_sub + 12) * sub.size := by
        have : (7 * d + C_sub + 12) * sub.size = (7 * d + C_sub + 11) * sub.size + sub.size := by
          ring
        omega
      calc sub.size + (pickMinCandidate tryTuple tuples hne_t).time
          ≤ sub.size + r ^ d * ((7 * d + C_sub + 11) * sub.size + 1) := Nat.add_le_add_left ht _
        _ ≤ sub.size + r ^ d * ((7 * d + C_sub + 12) * sub.size) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ h1) _
        _ = secondReductionConst d ε C_sub * sub.size := by unfold secondReductionConst; ring
    · rw [hres_eq, TimeM.ret_bind, TimeM.ret_bind, TimeM.ret_pure, hσ_best_eq]
      exact (htuple σ_best).2.1
    · rw [hres_eq, TimeM.ret_bind, TimeM.ret_bind, TimeM.ret_pure, hσ_best_eq]
      exact (htuple σ_best).2.2.1
    · rw [hres_eq, TimeM.ret_bind, TimeM.ret_bind, TimeM.ret_pure, hσ_best_eq]
      exact (htuple σ_best).2.2.2.1
    · rw [hres_eq, TimeM.ret_bind, TimeM.ret_bind, TimeM.ret_pure, hσ_best_eq,
        ← (htuple σ_best).2.2.2.2.1]
      have hle_good : (tryTuple σ_best).ret.2 ≤ (tryTuple σ_good).ret.2 := by
        rw [← hσ_best_eq]
        exact hpick.2.2 σ_good (Finset.mem_toList.mpr (Finset.mem_univ σ_good))
      have hgood_cost := (htuple σ_good).2.2.2.2.2
      have hopt_nn : 0 ≤ penOpt R I.cl pen := penOpt_nonneg fun x hx => (hpen_pos x hx).le
      have hmul : (1 + ε / 5) * (1 + ε / 4) ≤ 1 + ε / 2 := by nlinarith
      calc (tryTuple σ_best).ret.2
          ≤ (tryTuple σ_good).ret.2 := hle_good
        _ ≤ (1 + ε / 5) * ∑ Q ∈ secondGridPart R ε pen σ_good, penOpt Q I.cl pen := hgood_cost
        _ ≤ (1 + ε / 5) * ((1 + ε / 4) * penOpt R I.cl pen) := by
            have : (0 : ℝ) ≤ 1 + ε / 5 := by linarith
            exact mul_le_mul_of_nonneg_left hσ_good this
        _ = ((1 + ε / 5) * (1 + ε / 4)) * penOpt R I.cl pen := by ring
        _ ≤ (1 + ε / 2) * penOpt R I.cl pen := mul_le_mul_of_nonneg_right hmul hopt_nn

end SecondReductionAlgo

end Papers.arxiv_2402_15837
