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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2409_12936.Basic

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units

/-!
# Chromatic Number Bounds and Necessity for Möbius Recurrence

This module formalizes Section 2 of *Multiplicative recurrence of Möbius transformations*
(`arXiv:2409.12936`), establishing explicit upper bounds and exact chromatic numbers for
Archimedean and non-Archimedean ratio graphs, and deducing the necessity direction
`(ii) ⇒ (iii)` of the main theorem (`IsTopMultRecurrent.eq_and_dvd_lcm_of_mobiusSet`), in Lean
under standard Lean axioms.

## Main declarations

* `archimedeanSet`, `archimedeanGraph`, `chromaticNumber_archimedeanGraph_le`, and
  `exists_archimedeanSet_superset_of_ne`: chromatic number bound on `G_{α,β}` and containment
  of `R_{a,b,c,d}` when `a ≠ c`.
* `nonArchimedeanSet`, `nonArchimedeanGraph`, and `chromaticNumber_nonArchimedeanGraph_le`:
  explicit Dirichlet-character coloring bound `χ(G_{p,k}) ≤ p ^ k * (p - 1)`.
* `nonArchimedeanShiftSet`, `nonArchimedeanShiftGraph`, and
  `chromaticNumber_nonArchimedeanShiftGraph_eq_two`: exact 2-colorability `χ(G'_{p,k}) = 2` for
  `1 ≤ k`.
* `chromaticNumber_mobiusGraph_le_of_ne`, `chromaticNumber_mobiusGraph_le_of_eq_of_eq_val`, and
  `chromaticNumber_mobiusGraph_eq_two_of_eq_of_ne_val`: explicit chromatic bounds for `G_{a,b,c,d}`
  when `a ≠ c` or `a ∤ lcm(b, d)`.
* `IsTopMultRecurrent.eq_and_dvd_lcm_of_mobiusSet`: the implication `(ii) ⇒ (iii)` of the main
  theorem, showing that topological multiplicative recurrence of `R_{a,b,c,d}` implies `a = c` and
  `a ∣ lcm(b, d)`.

## Source correspondence

* Section 2 (`ultimate.tex`): `\label{prop:1}`, and the implication `(ii) ⇒ (iii)` of
  `\label{thm:main}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_12936

/-! ### Archimedean ratio sets and Archimedean chromatic bound -/

/-- The Archimedean ratio set `S_{α,β} := {r ∈ ℚ_{>0} | r ∈ (β⁻¹, α⁻¹) ∪ (α, β)}`. -/
def archimedeanSet (α β : ℝ) : Set ℚ :=
  {r : ℚ | 0 < r ∧ ((r : ℝ) ∈ Set.Ioo β⁻¹ α⁻¹ ∪ Set.Ioo α β)}

lemma archimedeanSet_def (α β : ℝ) :
    archimedeanSet α β =
      {r : ℚ | 0 < r ∧ ((r : ℝ) ∈ Set.Ioo β⁻¹ α⁻¹ ∪ Set.Ioo α β)} := by
  rfl

@[simp]
lemma mem_archimedeanSet_iff (α β : ℝ) (r : ℚ) :
    r ∈ archimedeanSet α β ↔ 0 < r ∧ ((r : ℝ) ∈ Set.Ioo β⁻¹ α⁻¹ ∪ Set.Ioo α β) := by
  rfl

lemma archimedeanSet_subset {α β : ℝ} (hα : 1 < α) :
    archimedeanSet α β ⊆ {r : ℚ | 0 < r ∧ r ≠ 1} := by
  intro r hr
  refine ⟨hr.1, fun hr1 ↦ ?_⟩
  subst hr1
  rcases hr.2 with ⟨_, hlt⟩ | ⟨hgt, _⟩
  · have hα_inv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
    norm_num at hlt
    linarith
  · norm_num at hgt
    linarith

/-- The Archimedean ratio graph `G_{α,β} := G(S_{α,β})` on `ℕ+`. -/
def archimedeanGraph (α β : ℝ) : SimpleGraph ℕ+ :=
  ratioGraph (archimedeanSet α β)

lemma archimedeanGraph_def (α β : ℝ) :
    archimedeanGraph α β = ratioGraph (archimedeanSet α β) := by
  rfl

/-- For `1 < α < β`, `χ(G_{α,β}) ≤ ⌈log(α * β) / log α⌉`. -/
theorem chromaticNumber_archimedeanGraph_le {α β : ℝ} (hα : 1 < α) (hαβ : α < β) :
    (archimedeanGraph α β).chromaticNumber ≤
      ((Nat.ceil (Real.log (α * β) / Real.log α) : ℕ) : ℕ∞) := by
  have hβ : 1 < β := hα.trans hαβ
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hlog_α_pos : 0 < Real.log α := Real.log_pos hα
  have hlog_β_pos : 0 < Real.log β := Real.log_pos hβ
  have hlog_αβ_pos : 0 < Real.log (α * β) := Real.log_pos (one_lt_mul_of_lt_of_le hα hβ.le)
  let k : ℕ := Nat.ceil (Real.log (α * β) / Real.log α)
  have hk_ge : Real.log (α * β) / Real.log α ≤ k := Nat.le_ceil _
  have hk_pos : 0 < k := by
    have hk_real_pos : (0 : ℝ) < k := (div_pos hlog_αβ_pos hlog_α_pos).trans_le hk_ge
    exact Nat.cast_pos.mp hk_real_pos
  have hk_real_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  let t : ℝ := (Real.log (α * β))⁻¹
  let col : ℕ+ → Fin k := fun n ↦
    let x := Int.fract (t * Real.log (n : ℝ))
    ⟨min (Nat.floor ((k : ℝ) * x)) (k - 1), by omega⟩
  have hcol_spec : ∀ n : ℕ+,
      ((col n : ℕ) : ℝ) ≤ (k : ℝ) * Int.fract (t * Real.log (n : ℝ)) ∧
        (k : ℝ) * Int.fract (t * Real.log (n : ℝ)) < ((col n : ℕ) : ℝ) + 1 := by
    intro n
    set x : ℝ := Int.fract (t * Real.log (n : ℝ))
    have hx0 : 0 ≤ x := Int.fract_nonneg _
    have hx1 : x < 1 := Int.fract_lt_one _
    have hkx0 : 0 ≤ (k : ℝ) * x := mul_nonneg hk_real_pos.le hx0
    have hkx_lt : (k : ℝ) * x < k := by
      calc (k : ℝ) * x < (k : ℝ) * 1 := mul_lt_mul_of_pos_left hx1 hk_real_pos
        _ = k := mul_one _
    have hfl_lt : Nat.floor ((k : ℝ) * x) < k := (Nat.floor_lt hkx0).mpr hkx_lt
    have hmin_eq : min (Nat.floor ((k : ℝ) * x)) (k - 1) = Nat.floor ((k : ℝ) * x) :=
      min_eq_left (Nat.le_pred_of_lt hfl_lt)
    have hcol_val : (col n : ℕ) = Nat.floor ((k : ℝ) * x) := hmin_eq
    rw [hcol_val]
    exact ⟨Nat.floor_le hkx0, Nat.lt_floor_add_one _⟩
  have hbad : ∀ {m n : ℕ+}, col m = col n →
      ¬((m : ℝ) / n ∈ Set.Ioo α β) := by
    intro m n hcmn hmn
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast m.pos
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast n.pos
    have hm_spec := hcol_spec m
    have hn_spec := hcol_spec n
    have hval_eq :
        ((col m : ℕ) : ℝ) = ((col n : ℕ) : ℝ) := congrArg (fun i : Fin k ↦ (i.1 : ℝ)) hcmn
    have hdiff_lt :
        |Int.fract (t * Real.log (m : ℝ)) - Int.fract (t * Real.log (n : ℝ))| < (k : ℝ)⁻¹ := by
      have h3 : |(k : ℝ) * (Int.fract (t * Real.log (m : ℝ)) -
          Int.fract (t * Real.log (n : ℝ)))| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      rw [abs_mul, abs_of_pos hk_real_pos] at h3
      calc |Int.fract (t * Real.log (m : ℝ)) - Int.fract (t * Real.log (n : ℝ))|
          = (k : ℝ)⁻¹ * ((k : ℝ) * |Int.fract (t * Real.log (m : ℝ)) -
              Int.fract (t * Real.log (n : ℝ))|) := by field_simp
        _ < (k : ℝ)⁻¹ * 1 := mul_lt_mul_of_pos_left h3 (inv_pos.mpr hk_real_pos)
        _ = (k : ℝ)⁻¹ := mul_one _
    have h_ratio_log :
        Real.log ((m : ℝ) / n) ∈ Set.Ioo (Real.log α) (Real.log β) :=
      ⟨Real.log_lt_log hα_pos hmn.1, Real.log_lt_log (div_pos hm_pos hn_pos) hmn.2⟩
    have ht_log_pos : 0 < t * Real.log ((m : ℝ) / n) :=
      mul_pos (inv_pos.mpr hlog_αβ_pos) (hlog_α_pos.trans h_ratio_log.1)
    have h_low : Real.log α / Real.log (α * β) < t * Real.log ((m : ℝ) / n) := by
      rw [div_eq_inv_mul]
      exact mul_lt_mul_of_pos_left h_ratio_log.1 (inv_pos.mpr hlog_αβ_pos)
    have h_high : t * Real.log ((m : ℝ) / n) < 1 - Real.log α / Real.log (α * β) := by
      have hsum : Real.log (α * β) = Real.log α + Real.log β :=
        Real.log_mul hα_pos.ne' hβ_pos.ne'
      have hdiff_eq : 1 - Real.log α / Real.log (α * β) = t * Real.log β := by
        have hpos : Real.log (α * β) ≠ 0 := hlog_αβ_pos.ne'
        dsimp [t]
        calc 1 - Real.log α / Real.log (α * β)
            = (Real.log (α * β) - Real.log α) / Real.log (α * β) := by field_simp [hpos]
          _ = Real.log β / Real.log (α * β) := by rw [hsum]; ring
          _ = (Real.log (α * β))⁻¹ * Real.log β := by rw [div_eq_inv_mul]
      rw [hdiff_eq]
      exact mul_lt_mul_of_pos_left h_ratio_log.2 (inv_pos.mpr hlog_αβ_pos)
    have hinv_k_le : (k : ℝ)⁻¹ ≤ Real.log α / Real.log (α * β) := by
      have hdiv_pos : 0 < Real.log (α * β) / Real.log α := div_pos hlog_αβ_pos hlog_α_pos
      have h2 : (k : ℝ)⁻¹ ≤ (Real.log (α * β) / Real.log α)⁻¹ :=
        inv_anti₀ hdiv_pos hk_ge
      simpa [inv_div] using h2
    have h_in_Ioo : t * Real.log ((m : ℝ) / n) ∈ Set.Ioo (k : ℝ)⁻¹ (1 - (k : ℝ)⁻¹) :=
      ⟨hinv_k_le.trans_lt h_low, h_high.trans_le (by linarith)⟩
    have hsub_eq : t * Real.log (m : ℝ) - t * Real.log (n : ℝ) = t * Real.log ((m : ℝ) / n) := by
      rw [Real.log_div hm_pos.ne' hn_pos.ne']
      ring
    set zm : ℤ := ⌊t * Real.log (m : ℝ)⌋
    set zn : ℤ := ⌊t * Real.log (n : ℝ)⌋
    have hcomb : Int.fract (t * Real.log (m : ℝ)) - Int.fract (t * Real.log (n : ℝ)) =
        t * Real.log ((m : ℝ) / n) - ((zm - zn : ℤ) : ℝ) := by
      change (t * Real.log (m : ℝ) - zm) - (t * Real.log (n : ℝ) - zn) = _
      rw [Int.cast_sub]
      linarith [hsub_eq]
    rw [hcomb] at hdiff_lt
    have hk_gt_one : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
    have hinv_le_one : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_gt_one
    have hlt1 : t * Real.log ((m : ℝ) / n) - ((zm - zn : ℤ) : ℝ) < (k : ℝ)⁻¹ :=
      (abs_lt.mp hdiff_lt).2
    have hlt2 : -((k : ℝ)⁻¹) < t * Real.log ((m : ℝ) / n) - ((zm - zn : ℤ) : ℝ) :=
      (abs_lt.mp hdiff_lt).1
    have h_upper_real : ((zm - zn : ℤ) : ℝ) < 2 := by linarith [h_in_Ioo.2, hlt2]
    have h_lower_real : (-1 : ℝ) < ((zm - zn : ℤ) : ℝ) := by linarith [h_in_Ioo.1, hlt1]
    have h_upper : zm - zn < 2 := by
      rw [← Int.cast_lt (R := ℝ)]
      simpa using h_upper_real
    have h_lower : -1 < zm - zn := by
      rw [← Int.cast_lt (R := ℝ)]
      simpa using h_lower_real
    have hz_int : zm - zn = 0 ∨ zm - zn = 1 := by omega
    rcases hz_int with hz0 | hz1
    · rw [hz0, Int.cast_zero, sub_zero, abs_of_pos ht_log_pos] at hdiff_lt
      linarith [h_in_Ioo.1]
    · rw [hz1, Int.cast_one] at hdiff_lt
      have hneg : t * Real.log ((m : ℝ) / n) - 1 < 0 := by linarith [h_in_Ioo.2]
      rw [abs_of_neg hneg] at hdiff_lt
      linarith [h_in_Ioo.2]
  have hvalid : ∀ {m n : ℕ+}, (archimedeanGraph α β).Adj m n → col m ≠ col n := by
    intro m n hadj hcmn
    rw [archimedeanGraph_def, ratioGraph_adj] at hadj
    rcases hadj.2 with hmn | hnm
    · rcases hmn.2 with h1 | h2
      · have hnm_mem : ((n : ℝ) / m) ∈ Set.Ioo α β := by
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast m.pos
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast n.pos
          have hrat_pos : (0 : ℝ) < (m : ℝ) / n := div_pos hm_pos hn_pos
          have h1' : β⁻¹ < (m : ℝ) / n := by simpa using h1.1
          have h2' : (m : ℝ) / n < α⁻¹ := by simpa using h1.2
          have h_left : α < ((m : ℝ) / n)⁻¹ := lt_inv_of_lt_inv₀ hrat_pos h2'
          have h_right : ((m : ℝ) / n)⁻¹ < β := inv_lt_of_inv_lt₀ hβ_pos h1'
          simpa [inv_div] using And.intro h_left h_right
        exact hbad hcmn.symm hnm_mem
      · exact hbad hcmn (by simpa using h2)
    · rcases hnm.2 with h1 | h2
      · have hmn_mem : ((m : ℝ) / n) ∈ Set.Ioo α β := by
          have hm_pos : (0 : ℝ) < m := by exact_mod_cast m.pos
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast n.pos
          have hrat_pos : (0 : ℝ) < (n : ℝ) / m := div_pos hn_pos hm_pos
          have h1' : β⁻¹ < (n : ℝ) / m := by simpa using h1.1
          have h2' : (n : ℝ) / m < α⁻¹ := by simpa using h1.2
          have h_left : α < ((n : ℝ) / m)⁻¹ := lt_inv_of_lt_inv₀ hrat_pos h2'
          have h_right : ((n : ℝ) / m)⁻¹ < β := inv_lt_of_inv_lt₀ hβ_pos h1'
          simpa [inv_div] using And.intro h_left h_right
        exact hbad hcmn hmn_mem
      · exact hbad hcmn.symm (by simpa using h2)
  have hcol : (archimedeanGraph α β).Coloring (Fin k) := SimpleGraph.Coloring.mk col hvalid
  have hable : (archimedeanGraph α β).Colorable k := by
    simpa [Fintype.card_fin] using hcol.colorable
  exact hable.chromaticNumber_le

/-- For `a ≠ c`, the Möbius ratio set `R_{a,b,c,d}` is contained in some Archimedean ratio set
`S_{α,β}` with `1 < α < β`. -/
theorem exists_archimedeanSet_superset_of_ne {a c : ℕ+} {b d : ℤ} (hac : a ≠ c) :
    ∃ α β : ℝ, 1 < α ∧ α < β ∧ mobiusSet a b c d ⊆ archimedeanSet α β := by
  let L : ℝ := max ((a : ℝ) / c) ((c : ℝ) / a)
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast a.pos
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast c.pos
  have hL_gt : 1 < L := by
    rcases lt_or_gt_of_ne hac with hlt | hgt
    · have hlt' : (a : ℝ) < c := by exact_mod_cast hlt
      exact lt_max_of_lt_right ((one_lt_div ha_pos).mpr hlt')
    · have hgt' : (c : ℝ) < a := by exact_mod_cast hgt
      exact lt_max_of_lt_left ((one_lt_div hc_pos).mpr hgt')
  let α₀ : ℝ := (1 + L) / 2
  have hα₀_gt : 1 < α₀ := by dsimp [α₀]; linarith
  have hα₀_lt_L : α₀ < L := by dsimp [α₀]; linarith
  let ε : ℝ := (L - α₀) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hL_sub_ε : α₀ < L - ε := by dsimp [ε]; linarith
  let C : ℝ :=
    2 * (|(a : ℝ) * d - (b : ℝ) * c| / (c : ℝ) ^ 2 +
      |(c : ℝ) * b - (a : ℝ) * d| / (a : ℝ) ^ 2) + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ,
      (C / ε + 2 * (|(d : ℝ)| / c + |(b : ℝ)| / a) + 4 : ℝ) < N₀ := exists_nat_gt _
  have htail : ∀ (n : ℕ+), N₀ ≤ (n : ℕ) → ∀ (r : ℚ),
      0 < r → r ≠ 1 → r = ((a : ℚ) * n + b) / ((c : ℚ) * n + d) →
      α₀ < max (r : ℝ) (r : ℝ)⁻¹ ∧ max (r : ℝ) (r : ℝ)⁻¹ < L + ε := by
    intro n hn r _hr0 _hr1 hr_eq
    have hnR : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast n.pos
    have hdn_half : |(d : ℝ)| / c ≤ (n : ℝ) / 2 := by
      have h1 : 0 ≤ C / ε := (div_pos hC_pos hε_pos).le
      have h2 : 0 ≤ |(b : ℝ)| / a := by positivity
      have h3 : 0 ≤ |(d : ℝ)| / c := by positivity
      linarith
    have hbn_half : |(b : ℝ)| / a ≤ (n : ℝ) / 2 := by
      have h1 : 0 ≤ C / ε := (div_pos hC_pos hε_pos).le
      have h2 : 0 ≤ |(d : ℝ)| / c := by positivity
      have h3 : 0 ≤ |(b : ℝ)| / a := by positivity
      linarith
    have hcn_half : (c : ℝ) * n / 2 ≤ (c : ℝ) * n + d := by
      have hd1 : |(d : ℝ)| ≤ (c : ℝ) * n / 2 := by
        calc |(d : ℝ)| = c * (|(d : ℝ)| / c) := by field_simp [hc_pos.ne']
          _ ≤ c * ((n : ℝ) / 2) := mul_le_mul_of_nonneg_left hdn_half hc_pos.le
          _ = (c : ℝ) * n / 2 := by ring
      have hd2 : -(d : ℝ) ≤ |(d : ℝ)| := neg_le_abs _
      linarith
    have han_half : (a : ℝ) * n / 2 ≤ (a : ℝ) * n + b := by
      have hb1 : |(b : ℝ)| ≤ (a : ℝ) * n / 2 := by
        calc |(b : ℝ)| = a * (|(b : ℝ)| / a) := by field_simp [ha_pos.ne']
          _ ≤ a * ((n : ℝ) / 2) := mul_le_mul_of_nonneg_left hbn_half ha_pos.le
          _ = (a : ℝ) * n / 2 := by ring
      have hb2 : -(b : ℝ) ≤ |(b : ℝ)| := neg_le_abs _
      linarith
    have hden1_pos : (0 : ℝ) < (c : ℝ) * n + d := by
      have hcn_pos : 0 < (c : ℝ) * n / 2 := by positivity
      linarith
    have hnum1_pos : (0 : ℝ) < (a : ℝ) * n + b := by
      have han_pos : 0 < (a : ℝ) * n / 2 := by positivity
      linarith
    have hrR_eq : (r : ℝ) = ((a : ℝ) * n + b) / ((c : ℝ) * n + d) := by
      have hq := congrArg (fun q : ℚ ↦ (q : ℝ)) hr_eq
      simpa using hq
    have hrR_inv_eq : (r : ℝ)⁻¹ = ((c : ℝ) * n + d) / ((a : ℝ) * n + b) := by
      rw [hrR_eq, inv_div]
    have hn_gt : C / ε < n := by
      have h1 : 0 ≤ |(d : ℝ)| / c := by positivity
      have h2 : 0 ≤ |(b : ℝ)| / a := by positivity
      linarith
    have hdiff1 : |(r : ℝ) - (a : ℝ) / c| < ε := by
      rw [hrR_eq]
      have hid : ((a : ℝ) * n + b) / ((c : ℝ) * n + d) - (a : ℝ) / c =
          ((b : ℝ) * c - (a : ℝ) * d) / (c * ((c : ℝ) * n + d)) := by
        have hc0 : (c : ℝ) ≠ 0 := hc_pos.ne'
        have hd0 : (c : ℝ) * n + d ≠ 0 := hden1_pos.ne'
        rw [div_sub_div _ _ hd0 hc0]
        congr 1 <;> ring
      rw [hid, abs_div, abs_of_pos (mul_pos hc_pos hden1_pos)]
      have hden_ge : (c : ℝ) ^ 2 * n / 2 ≤ c * ((c : ℝ) * n + d) := by
        calc (c : ℝ) ^ 2 * n / 2 = c * ((c : ℝ) * n / 2) := by ring
          _ ≤ c * ((c : ℝ) * n + d) := mul_le_mul_of_nonneg_left hcn_half hc_pos.le
      have hfrac1 : |(b : ℝ) * c - (a : ℝ) * d| / (c * ((c : ℝ) * n + d)) ≤
          2 * |(b : ℝ) * c - (a : ℝ) * d| / ((c : ℝ) ^ 2 * n) := by
        calc |(b : ℝ) * c - (a : ℝ) * d| / (c * ((c : ℝ) * n + d))
            ≤ |(b : ℝ) * c - (a : ℝ) * d| / ((c : ℝ) ^ 2 * n / 2) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
          _ = 2 * |(b : ℝ) * c - (a : ℝ) * d| / ((c : ℝ) ^ 2 * n) := by ring
      have hbound_num : 2 * |(b : ℝ) * c - (a : ℝ) * d| / (c : ℝ) ^ 2 ≤ C := by
        have h1 : |(b : ℝ) * c - (a : ℝ) * d| = |(a : ℝ) * d - (b : ℝ) * c| := abs_sub_comm _ _
        have h2 : 0 ≤ |(c : ℝ) * b - (a : ℝ) * d| / (a : ℝ) ^ 2 := by positivity
        dsimp [C]
        calc 2 * |(b : ℝ) * c - (a : ℝ) * d| / (c : ℝ) ^ 2
            = 2 * (|(a : ℝ) * d - (b : ℝ) * c| / (c : ℝ) ^ 2) := by rw [h1]; ring
          _ ≤ 2 * (|(a : ℝ) * d - (b : ℝ) * c| / (c : ℝ) ^ 2 +
              |(c : ℝ) * b - (a : ℝ) * d| / (a : ℝ) ^ 2) + 1 := by linarith
      calc |(b : ℝ) * c - (a : ℝ) * d| / (c * ((c : ℝ) * n + d))
          ≤ 2 * |(b : ℝ) * c - (a : ℝ) * d| / ((c : ℝ) ^ 2 * n) := hfrac1
        _ = (2 * |(b : ℝ) * c - (a : ℝ) * d| / (c : ℝ) ^ 2) / n := by ring
        _ ≤ C / n := div_le_div_of_nonneg_right hbound_num hn_pos.le
        _ < C / (C / ε) := div_lt_div_of_pos_left hC_pos (div_pos hC_pos hε_pos) hn_gt
        _ = ε := by field_simp [hC_pos.ne', hε_pos.ne']
    have hdiff2 : |(r : ℝ)⁻¹ - (c : ℝ) / a| < ε := by
      rw [hrR_inv_eq]
      have hid : ((c : ℝ) * n + d) / ((a : ℝ) * n + b) - (c : ℝ) / a =
          ((d : ℝ) * a - (c : ℝ) * b) / (a * ((a : ℝ) * n + b)) := by
        have ha0 : (a : ℝ) ≠ 0 := ha_pos.ne'
        have hn0 : (a : ℝ) * n + b ≠ 0 := hnum1_pos.ne'
        rw [div_sub_div _ _ hn0 ha0]
        congr 1 <;> ring
      rw [hid, abs_div, abs_of_pos (mul_pos ha_pos hnum1_pos)]
      have hden_ge : (a : ℝ) ^ 2 * n / 2 ≤ a * ((a : ℝ) * n + b) := by
        calc (a : ℝ) ^ 2 * n / 2 = a * ((a : ℝ) * n / 2) := by ring
          _ ≤ a * ((a : ℝ) * n + b) := mul_le_mul_of_nonneg_left han_half ha_pos.le
      have hfrac1 : |(d : ℝ) * a - (c : ℝ) * b| / (a * ((a : ℝ) * n + b)) ≤
          2 * |(d : ℝ) * a - (c : ℝ) * b| / ((a : ℝ) ^ 2 * n) := by
        calc |(d : ℝ) * a - (c : ℝ) * b| / (a * ((a : ℝ) * n + b))
            ≤ |(d : ℝ) * a - (c : ℝ) * b| / ((a : ℝ) ^ 2 * n / 2) :=
              div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
          _ = 2 * |(d : ℝ) * a - (c : ℝ) * b| / ((a : ℝ) ^ 2 * n) := by ring
      have hbound_num : 2 * |(d : ℝ) * a - (c : ℝ) * b| / (a : ℝ) ^ 2 ≤ C := by
        have h1 : |(d : ℝ) * a - (c : ℝ) * b| = |(c : ℝ) * b - (a : ℝ) * d| := by
          rw [mul_comm (d : ℝ) a, abs_sub_comm]
        have h2 : 0 ≤ |(a : ℝ) * d - (b : ℝ) * c| / (c : ℝ) ^ 2 := by positivity
        dsimp [C]
        calc 2 * |(d : ℝ) * a - (c : ℝ) * b| / (a : ℝ) ^ 2
            = 2 * (|(c : ℝ) * b - (a : ℝ) * d| / (a : ℝ) ^ 2) := by rw [h1]; ring
          _ ≤ 2 * (|(a : ℝ) * d - (b : ℝ) * c| / (c : ℝ) ^ 2 +
              |(c : ℝ) * b - (a : ℝ) * d| / (a : ℝ) ^ 2) + 1 := by linarith
      calc |(d : ℝ) * a - (c : ℝ) * b| / (a * ((a : ℝ) * n + b))
          ≤ 2 * |(d : ℝ) * a - (c : ℝ) * b| / ((a : ℝ) ^ 2 * n) := hfrac1
        _ = (2 * |(d : ℝ) * a - (c : ℝ) * b| / (a : ℝ) ^ 2) / n := by ring
        _ ≤ C / n := div_le_div_of_nonneg_right hbound_num hn_pos.le
        _ < C / (C / ε) := div_lt_div_of_pos_left hC_pos (div_pos hC_pos hε_pos) hn_gt
        _ = ε := by field_simp [hC_pos.ne', hε_pos.ne']
    constructor
    · rcases le_total ((a : ℝ) / c) ((c : ℝ) / a) with hle | hle
      · have hL_eq : L = (c : ℝ) / a := max_eq_right hle
        have hlo : (c : ℝ) / a - ε < (r : ℝ)⁻¹ := by linarith [(abs_lt.mp hdiff2).1]
        have : α₀ < (r : ℝ)⁻¹ := by linarith [hL_sub_ε, hL_eq]
        exact this.trans_le (le_max_right _ _)
      · have hL_eq : L = (a : ℝ) / c := max_eq_left hle
        have hlo : (a : ℝ) / c - ε < (r : ℝ) := by linarith [(abs_lt.mp hdiff1).1]
        have : α₀ < (r : ℝ) := by linarith [hL_sub_ε, hL_eq]
        exact this.trans_le (le_max_left _ _)
    · have h1 : (r : ℝ) < L + ε := by
        have hle1 : (a : ℝ) / c ≤ L := le_max_left _ _
        linarith [(abs_lt.mp hdiff1).2]
      have h2 : (r : ℝ)⁻¹ < L + ε := by
        have hle2 : (c : ℝ) / a ≤ L := le_max_right _ _
        linarith [(abs_lt.mp hdiff2).2]
      exact max_lt h1 h2
  let f : ℕ+ → ℝ := fun n ↦
    let q : ℚ := ((a : ℚ) * n + b) / ((c : ℚ) * n + d)
    if 0 < q ∧ q ≠ 1 then max (q : ℝ) (q : ℝ)⁻¹ else α₀
  have hf_gt : ∀ n : ℕ+, 1 < f n := by
    intro n
    dsimp [f]
    split_ifs with h
    · have hq0 : (0 : ℝ) < ((((a : ℚ) * n + b) / ((c : ℚ) * n + d) : ℚ) : ℝ) := by
        exact_mod_cast h.1
      have hq1 : ((((a : ℚ) * n + b) / ((c : ℚ) * n + d) : ℚ) : ℝ) ≠ 1 := by
        exact_mod_cast h.2
      rcases lt_or_gt_of_ne hq1 with hlt | hgt
      · exact lt_max_of_lt_right ((one_lt_inv₀ hq0).mpr hlt)
      · exact lt_max_of_lt_left hgt
    · exact hα₀_gt
  let S : Finset ℕ := (Finset.range N₀).filter (fun m ↦ 0 < m)
  let vals : Finset ℝ := insert α₀ (S.image fun m ↦ if hm : 0 < m then f ⟨m, hm⟩ else α₀)
  have hvals_ne : vals.Nonempty := Finset.insert_nonempty _ _
  let mval : ℝ := vals.inf' hvals_ne id
  let Mval : ℝ := max (vals.sup' hvals_ne id) (L + ε)
  have hmval_gt : 1 < mval := by
    dsimp [mval]
    rw [Finset.lt_inf'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hα₀_gt
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hxS
      split_ifs with hm
      · exact hf_gt ⟨m, hm⟩
      · exact hα₀_gt
  have hMval_ge_mval : mval ≤ Mval := by
    have hα₀_le : mval ≤ α₀ := Finset.inf'_le id (Finset.mem_insert_self _ _)
    have hα₀_le_sup : α₀ ≤ vals.sup' hvals_ne id :=
      Finset.le_sup' id (Finset.mem_insert_self _ _)
    exact hα₀_le.trans (hα₀_le_sup.trans (le_max_left _ _))
  let α : ℝ := (1 + mval) / 2
  let β : ℝ := Mval + 1
  have hα_gt : 1 < α := by dsimp [α]; linarith
  have hα_lt_mval : α < mval := by dsimp [α]; linarith
  have hα_lt_β : α < β := by
    have : Mval < β := by dsimp [β]; linarith
    exact hα_lt_mval.trans (hMval_ge_mval.trans_lt this)
  refine ⟨α, β, hα_gt, hα_lt_β, ?_⟩
  intro r hr
  rcases (mem_mobiusSet_iff_exists a b c d r).mp hr with ⟨hr0, hr1, n, hr_eq⟩
  rw [mem_archimedeanSet_iff]
  refine ⟨hr0, ?_⟩
  have hmax_mem : α < max (r : ℝ) (r : ℝ)⁻¹ ∧ max (r : ℝ) (r : ℝ)⁻¹ < β := by
    by_cases hn : N₀ ≤ (n : ℕ)
    · obtain ⟨hlo, hhi⟩ := htail n hn r hr0 hr1 hr_eq
      have hmval_le_α₀ : mval ≤ α₀ := Finset.inf'_le id (Finset.mem_insert_self _ _)
      have hα_lt_α₀ : α < α₀ := hα_lt_mval.trans_le hmval_le_α₀
      have hhi' : max (r : ℝ) (r : ℝ)⁻¹ < β := by
        have hM : L + ε ≤ Mval := le_max_right _ _
        have hB : Mval < β := by dsimp [β]; linarith
        exact hhi.trans_le (hM.trans hB.le)
      exact ⟨hα_lt_α₀.trans hlo, hhi'⟩
    · have hnlt : (n : ℕ) < N₀ := not_le.mp hn
      have hnS : (n : ℕ) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnlt, n.pos⟩
      let g : ℕ → ℝ := fun m ↦ if hm : 0 < m then f ⟨m, hm⟩ else α₀
      have hfn_eq : g (n : ℕ) = max (r : ℝ) (r : ℝ)⁻¹ := by
        have hnpn : (⟨(n : ℕ), n.pos⟩ : ℕ+) = n := PNat.coe_injective rfl
        have hcond : 0 < ((a : ℚ) * n + b) / ((c : ℚ) * n + d) ∧
            ((a : ℚ) * n + b) / ((c : ℚ) * n + d) ≠ 1 := ⟨hr_eq ▸ hr0, hr_eq ▸ hr1⟩
        dsimp [g]
        split_ifs with hm
        · rw [hnpn]
          dsimp [f]
          split_ifs with hq
          · rw [← hr_eq]
          · exact False.elim (hq hcond)
        · exact False.elim (hm n.pos)
      have hfn_mem : g (n : ℕ) ∈ vals :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hnS)
      have hlo : mval ≤ max (r : ℝ) (r : ℝ)⁻¹ := by
        rw [← hfn_eq]
        exact Finset.inf'_le id hfn_mem
      have hhi : max (r : ℝ) (r : ℝ)⁻¹ ≤ Mval := by
        rw [← hfn_eq]
        exact (Finset.le_sup' id hfn_mem).trans (le_max_left _ _)
      have hB : Mval < β := by dsimp [β]; linarith
      exact ⟨hα_lt_mval.trans_le hlo, hhi.trans_lt hB⟩
  have hrR0 : (0 : ℝ) < r := by exact_mod_cast hr0
  have hrR1 : (r : ℝ) ≠ 1 := by exact_mod_cast hr1
  rcases lt_or_gt_of_ne hrR1 with hlt1 | hgt1
  · left
    have hmax_eq : max (r : ℝ) (r : ℝ)⁻¹ = (r : ℝ)⁻¹ :=
      max_eq_right (hlt1.le.trans ((one_lt_inv₀ hrR0).mpr hlt1).le)
    rw [hmax_eq] at hmax_mem
    have hα_pos : 0 < α := zero_lt_one.trans hα_gt
    exact ⟨inv_lt_of_inv_lt₀ hrR0 hmax_mem.2, lt_inv_of_lt_inv₀ hα_pos hmax_mem.1⟩
  · right
    have hmax_eq : max (r : ℝ) (r : ℝ)⁻¹ = r :=
      max_eq_left ((inv_lt_one_of_one_lt₀ hgt1).le.trans hgt1.le)
    rw [hmax_eq] at hmax_mem
    exact hmax_mem

/-! ### Non-Archimedean ratio sets and chromatic bounds -/

/-- The non-Archimedean ratio set
`T_{p,k} := {r ∈ ℚ_{>0} | v_p(r) = 0 ∧ v_p(r - 1) ≤ k}`. -/
def nonArchimedeanSet (p k : ℕ) : Set ℚ :=
  {r : ℚ | 0 < r ∧ enatPadicValRat p r = 0 ∧
    ∃ z : ℤ, enatPadicValRat p (r - 1) = (z : WithTop ℤ) ∧ z ≤ (k : ℤ)}

lemma nonArchimedeanSet_def (p k : ℕ) :
    nonArchimedeanSet p k =
      {r : ℚ | 0 < r ∧ enatPadicValRat p r = 0 ∧
        ∃ z : ℤ, enatPadicValRat p (r - 1) = (z : WithTop ℤ) ∧ z ≤ (k : ℤ)} := by
  rfl

@[simp]
lemma mem_nonArchimedeanSet_iff (p k : ℕ) (r : ℚ) :
    r ∈ nonArchimedeanSet p k ↔
      0 < r ∧ enatPadicValRat p r = 0 ∧
        ∃ z : ℤ, enatPadicValRat p (r - 1) = (z : WithTop ℤ) ∧ z ≤ (k : ℤ) := by
  rfl

lemma nonArchimedeanSet_subset (p k : ℕ) :
    nonArchimedeanSet p k ⊆ {r : ℚ | 0 < r ∧ r ≠ 1} := by
  intro r hr
  refine ⟨hr.1, fun hr1 ↦ ?_⟩
  subst hr1
  rcases hr.2.2 with ⟨z, hz, _⟩
  rw [sub_self, enatPadicValRat_zero] at hz
  exact WithTop.top_ne_coe hz

/-- The non-Archimedean ratio graph `G_{p,k} := G(T_{p,k})` on `ℕ+`. -/
def nonArchimedeanGraph (p k : ℕ) : SimpleGraph ℕ+ :=
  ratioGraph (nonArchimedeanSet p k)

lemma nonArchimedeanGraph_def (p k : ℕ) :
    nonArchimedeanGraph p k = ratioGraph (nonArchimedeanSet p k) := by
  rfl

/-- For a prime `p` and `k : ℕ`, `χ(G_{p,k}) ≤ p ^ k * (p - 1)`. -/
theorem chromaticNumber_nonArchimedeanGraph_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (nonArchimedeanGraph p k).chromaticNumber ≤ ((p ^ k * (p - 1) : ℕ) : ℕ∞) := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  let _ := hpFact
  have hpk1_pos : 0 < p ^ (k + 1) := pow_pos hp.pos (k + 1)
  have hNeZero : NeZero (p ^ (k + 1)) := ⟨hpk1_pos.ne'⟩
  let _ := hNeZero
  let pPart : ℕ+ → ℕ := fun n ↦ multiplicity p (n : ℕ)
  let primeToP : ℕ+ → ℕ := fun n ↦ (n : ℕ) / p ^ (pPart n)
  have hpow_dvd : ∀ n : ℕ+, p ^ (pPart n) ∣ (n : ℕ) :=
    fun n ↦ pow_multiplicity_dvd p (n : ℕ)
  have hnot_dvd : ∀ n : ℕ+, ¬p ∣ primeToP n := by
    intro n hdvd
    have hmul : multiplicity p (primeToP n) = 0 := by
      dsimp [primeToP, pPart]
      rw [Nat.multiplicity_div_pow (hpow_dvd n), Nat.sub_self]
    have hpos : 1 ≤ multiplicity p (primeToP n) := by
      have hne0 : primeToP n ≠ 0 := by
        intro h0
        have hmul0 : (n : ℕ) = p ^ (pPart n) * primeToP n :=
          (Nat.mul_div_cancel' (hpow_dvd n)).symm
        rw [h0, mul_zero] at hmul0
        exact n.ne_zero hmul0
      exact one_le_multiplicity_of_dvd hne0 hdvd
    omega
  have hcop : ∀ n : ℕ+, (primeToP n).Coprime (p ^ (k + 1)) := by
    intro n
    rw [Nat.coprime_pow_right_iff (Nat.succ_pos k)]
    exact (hp.coprime_iff_not_dvd.mpr (hnot_dvd n)).symm
  let col : ℕ+ → (ZMod (p ^ (k + 1)))ˣ := fun n ↦ ZMod.unitOfCoprime (primeToP n) (hcop n)
  have hbad : ∀ {m n : ℕ+}, col m = col n → ¬(((m : ℚ) / n) ∈ nonArchimedeanSet p k) := by
    intro m n hcmn hmem
    rcases hmem with ⟨-, hv0, z, hzv, hzk⟩
    have hm_pos : (0 : ℚ) < m := by exact_mod_cast m.pos
    have hn_pos : (0 : ℚ) < n := by exact_mod_cast n.pos
    have hm_ne : (m : ℚ) ≠ 0 := hm_pos.ne'
    have hn_ne : (n : ℚ) ≠ 0 := hn_pos.ne'
    have hsub_ne : (m : ℚ) / n - 1 ≠ 0 := by
      intro h0
      rw [h0, enatPadicValRat_zero] at hzv
      exact WithTop.top_ne_coe hzv
    have hv0_rat : padicValRat p ((m : ℚ) / n) = 0 := by
      rw [enatPadicValRat_of_ne_zero p (div_ne_zero hm_ne hn_ne)] at hv0
      exact WithTop.coe_eq_coe.mp (by simpa using hv0)
    have hvm_eq_vn : pPart m = pPart n := by
      rw [padicValRat.div hm_ne hn_ne, padicValRat.of_nat, padicValRat.of_nat] at hv0_rat
      dsimp [pPart]
      omega
    have hmod : primeToP m ≡ primeToP n [MOD p ^ (k + 1)] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have hu : ((col m : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) =
          ((col n : (ZMod (p ^ (k + 1)))ˣ) : ZMod (p ^ (k + 1))) :=
        congrArg Units.val hcmn
      simpa [col, ZMod.coe_unitOfCoprime] using hu
    have hdvd_int : ((p : ℤ) ^ (k + 1)) ∣ (primeToP m : ℤ) - (primeToP n : ℤ) := by
      have hdvd' : ((p ^ (k + 1) : ℕ) : ℤ) ∣ (primeToP n : ℤ) - (primeToP m : ℤ) :=
        Nat.modEq_iff_dvd.mp hmod
      simpa using hdvd'.neg_right
    have hm'_pos : 0 < primeToP m :=
      Nat.div_pos (Nat.le_of_dvd m.pos (hpow_dvd m)) (pow_pos hp.pos _)
    have hn'_pos : 0 < primeToP n :=
      Nat.div_pos (Nat.le_of_dvd n.pos (hpow_dvd n)) (pow_pos hp.pos _)
    have hm_eq : (m : ℚ) = (p : ℚ) ^ (pPart m) * (primeToP m : ℚ) := by
      have hN : (m : ℕ) = p ^ (pPart m) * primeToP m := (Nat.mul_div_cancel' (hpow_dvd m)).symm
      exact_mod_cast hN
    have hn_eq : (n : ℚ) = (p : ℚ) ^ (pPart n) * (primeToP n : ℚ) := by
      have hN : (n : ℕ) = p ^ (pPart n) * primeToP n := (Nat.mul_div_cancel' (hpow_dvd n)).symm
      exact_mod_cast hN
    have hratio_eq : (m : ℚ) / n - 1 =
        ((primeToP m : ℤ) - (primeToP n : ℤ) : ℤ) / (primeToP n : ℚ) := by
      rw [hm_eq, hn_eq, hvm_eq_vn]
      have hp_pow_ne : (p : ℚ) ^ (pPart n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hn'_ne : (primeToP n : ℚ) ≠ 0 := by exact_mod_cast hn'_pos.ne'
      field_simp [hp_pow_ne, hn'_ne]
      push_cast
      ring
    have hdiff_ne : ((primeToP m : ℤ) - (primeToP n : ℤ)) ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, zero_div] at hratio_eq
      exact hsub_ne hratio_eq
    have hn'_neQ : (primeToP n : ℚ) ≠ 0 := by exact_mod_cast hn'_pos.ne'
    have hval_sub : padicValRat p ((m : ℚ) / n - 1) =
        (padicValInt p ((primeToP m : ℤ) - (primeToP n : ℤ)) : ℤ) := by
      rw [hratio_eq, padicValRat.div (by exact_mod_cast hdiff_ne) hn'_neQ,
        padicValRat.of_int, padicValRat.of_nat]
      have hvn' : multiplicity p (primeToP n) = 0 :=
        multiplicity_eq_zero_of_not_dvd (hnot_dvd n)
      rw [hvn', Nat.cast_zero, sub_zero]
    have hge : k + 1 ≤ padicValInt p ((primeToP m : ℤ) - (primeToP n : ℤ)) := by
      rcases (padicValInt_dvd_iff (p := p) (k + 1) _).mp hdvd_int with h0 | hle
      · exact False.elim (hdiff_ne h0)
      · exact hle
    have hz_eq : z = padicValRat p ((m : ℚ) / n - 1) := by
      rw [enatPadicValRat_of_ne_zero p hsub_ne] at hzv
      exact (WithTop.coe_eq_coe.mp hzv).symm
    rw [hz_eq, hval_sub] at hzk
    omega
  have hvalid : ∀ {m n : ℕ+}, (nonArchimedeanGraph p k).Adj m n → col m ≠ col n := by
    intro m n hadj hcmn
    rw [nonArchimedeanGraph_def, ratioGraph_adj] at hadj
    rcases hadj.2 with hmn | hnm
    · exact hbad hcmn hmn
    · exact hbad hcmn.symm hnm
  have hcol : (nonArchimedeanGraph p k).Coloring (ZMod (p ^ (k + 1)))ˣ :=
    SimpleGraph.Coloring.mk col hvalid
  have hcard : Fintype.card (ZMod (p ^ (k + 1)))ˣ = p ^ k * (p - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (Nat.succ_pos k)]
    simp
  have hable : (nonArchimedeanGraph p k).Colorable (p ^ k * (p - 1)) := by
    simpa [hcard] using hcol.colorable
  exact hable.chromaticNumber_le

/-- The non-Archimedean shifted valuation set `T'_{p,k} := {r ∈ ℚ_{>0} | |v_p(r)| = k}`. -/
def nonArchimedeanShiftSet (p k : ℕ) : Set ℚ :=
  {r : ℚ | 0 < r ∧ ∃ z : ℤ, enatPadicValRat p r = (z : WithTop ℤ) ∧ z.natAbs = k}

lemma nonArchimedeanShiftSet_def (p k : ℕ) :
    nonArchimedeanShiftSet p k =
      {r : ℚ | 0 < r ∧ ∃ z : ℤ, enatPadicValRat p r = (z : WithTop ℤ) ∧ z.natAbs = k} := by
  rfl

@[simp]
lemma mem_nonArchimedeanShiftSet_iff (p k : ℕ) (r : ℚ) :
    r ∈ nonArchimedeanShiftSet p k ↔
      0 < r ∧ ∃ z : ℤ, enatPadicValRat p r = (z : WithTop ℤ) ∧ z.natAbs = k := by
  rfl

lemma nonArchimedeanShiftSet_subset {p k : ℕ} (hk : 1 ≤ k) :
    nonArchimedeanShiftSet p k ⊆ {r : ℚ | 0 < r ∧ r ≠ 1} := by
  intro r hr
  refine ⟨hr.1, fun hr1 ↦ ?_⟩
  subst hr1
  rcases hr.2 with ⟨z, hz, hzk⟩
  have h0 : enatPadicValRat p 1 = 0 := by
    rw [enatPadicValRat_of_ne_zero p one_ne_zero, padicValRat.one]
    rfl
  rw [h0] at hz
  have hz0 : z = 0 := by exact_mod_cast (WithTop.coe_eq_coe.mp hz).symm
  omega

/-- The non-Archimedean shifted ratio graph `G'_{p,k} := G(T'_{p,k})` on `ℕ+`. -/
def nonArchimedeanShiftGraph (p k : ℕ) : SimpleGraph ℕ+ :=
  ratioGraph (nonArchimedeanShiftSet p k)

lemma nonArchimedeanShiftGraph_def (p k : ℕ) :
    nonArchimedeanShiftGraph p k = ratioGraph (nonArchimedeanShiftSet p k) := by
  rfl

/-- For a prime `p` and `1 ≤ k`, `χ(G'_{p,k}) = 2`. -/
theorem chromaticNumber_nonArchimedeanShiftGraph_eq_two {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) : (nonArchimedeanShiftGraph p k).chromaticNumber = 2 := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  let _ := hpFact
  have hle : (nonArchimedeanShiftGraph p k).chromaticNumber ≤ 2 := by
    let col : ℕ+ → ZMod 2 := fun n ↦ ((multiplicity p (n : ℕ) / k : ℕ) : ZMod 2)
    have hbad : ∀ {m n : ℕ+}, col m = col n →
        ¬(((m : ℚ) / n) ∈ nonArchimedeanShiftSet p k) := by
      intro m n hcmn hmem
      rcases hmem with ⟨-, z, hzv, hzk⟩
      have hm_pos : (0 : ℚ) < m := by exact_mod_cast m.pos
      have hn_pos : (0 : ℚ) < n := by exact_mod_cast n.pos
      have hrat_ne : (m : ℚ) / n ≠ 0 := div_ne_zero hm_pos.ne' hn_pos.ne'
      have hval_eq :
          ((multiplicity p (m : ℕ) : ℤ) - (multiplicity p (n : ℕ) : ℤ)) = z := by
        rw [enatPadicValRat_of_ne_zero p hrat_ne, padicValRat.div hm_pos.ne' hn_pos.ne',
          padicValRat.of_nat, padicValRat.of_nat] at hzv
        exact WithTop.coe_eq_coe.mp hzv
      have hdiff_abs :
          |(multiplicity p (m : ℕ) : ℤ) - (multiplicity p (n : ℕ) : ℤ)| = (k : ℤ) := by
        rw [hval_eq, ← hzk]
        exact Int.abs_eq_natAbs z
      have hmod2 : multiplicity p (m : ℕ) / k ≡ multiplicity p (n : ℕ) / k [MOD 2] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        exact hcmn
      have hk_pos : 0 < k := hk
      have hdiv_parity : ∀ a b : ℕ, |(a : ℤ) - (b : ℤ)| = (k : ℤ) →
          ¬(a / k ≡ b / k [MOD 2]) := by
        intro a b hab hmod
        wlog hba : b ≤ a generalizing a b
        · have hab' : |(b : ℤ) - (a : ℤ)| = (k : ℤ) := by rwa [abs_sub_comm]
          exact this b a hab' hmod.symm (le_of_not_ge hba)
        have hadd : a = b + k := by
          have hsub_nonneg : (0 : ℤ) ≤ (a : ℤ) - (b : ℤ) := by
            have : (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast hba
            linarith
          rw [abs_of_nonneg hsub_nonneg] at hab
          exact_mod_cast (show (a : ℤ) = (b : ℤ) + (k : ℤ) by linarith)
        have hdiv : a / k = b / k + 1 := by
          rw [hadd, Nat.add_div_right _ hk_pos]
        rw [hdiv] at hmod
        have hdvd : (2 : ℤ) ∣ ((b / k : ℕ) : ℤ) - ((b / k + 1 : ℕ) : ℤ) := by
          simpa using Nat.modEq_iff_dvd.mp hmod
        push_cast at hdvd
        have hneg : ((b / k : ℤ) - ((b / k : ℤ) + 1)) = -1 := by ring
        rw [hneg] at hdvd
        exact absurd (Int.le_of_dvd one_pos (dvd_neg.mp hdvd)) (by decide)
      exact hdiv_parity (multiplicity p (m : ℕ)) (multiplicity p (n : ℕ)) hdiff_abs hmod2
    have hvalid : ∀ {m n : ℕ+}, (nonArchimedeanShiftGraph p k).Adj m n → col m ≠ col n := by
      intro m n hadj hcmn
      rw [nonArchimedeanShiftGraph_def, ratioGraph_adj] at hadj
      rcases hadj.2 with hmn | hnm
      · exact hbad hcmn hmn
      · exact hbad hcmn.symm hnm
    have hcol : (nonArchimedeanShiftGraph p k).Coloring (ZMod 2) :=
      SimpleGraph.Coloring.mk col hvalid
    have hable : (nonArchimedeanShiftGraph p k).Colorable 2 := by
      simpa [ZMod.card] using hcol.colorable
    exact hable.chromaticNumber_le
  have hge : 2 ≤ (nonArchimedeanShiftGraph p k).chromaticNumber := by
    let v₁ : ℕ+ := 1
    let v₂ : ℕ+ := ⟨p ^ k, pow_pos hp.pos k⟩
    have hv_ne : v₁ ≠ v₂ := by
      intro heq
      have hcoe : (1 : ℕ) = p ^ k := congrArg (fun x : ℕ+ ↦ (x : ℕ)) heq
      have hp_pow_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      omega
    have hv_mem : ((v₂ : ℚ) / v₁) ∈ nonArchimedeanShiftSet p k := by
      have hv₂_pos : (0 : ℚ) < v₂ := by exact_mod_cast v₂.pos
      rw [mem_nonArchimedeanShiftSet_iff]
      refine ⟨div_pos hv₂_pos one_pos, (k : ℤ), ?_, ?_⟩
      · have hv₁_eq : (v₁ : ℚ) = 1 := rfl
        have hv₂_eq : (v₂ : ℚ) = (p : ℚ) ^ k := by
          have : (v₂ : ℕ) = p ^ k := rfl
          exact_mod_cast this
        rw [hv₁_eq, div_one, hv₂_eq, enatPadicValRat_of_ne_zero p (pow_ne_zero k
          (by exact_mod_cast hp.ne_zero)), padicValRat.pow, padicValRat.of_nat,
          Nat.Prime.multiplicity_self, Nat.cast_one, mul_one]
      · simp
    have hadj : (nonArchimedeanShiftGraph p k).Adj v₁ v₂ := by
      rw [nonArchimedeanShiftGraph_def, ratioGraph_adj]
      exact ⟨hv_ne, Or.inr hv_mem⟩
    have hclique : (nonArchimedeanShiftGraph p k).IsClique ({v₁, v₂} : Finset ℕ+) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · exact hadj
      · exact hadj.symm
      · exact False.elim (hxy rfl)
    have hcard : ({v₁, v₂} : Finset ℕ+).card = 2 := Finset.card_pair hv_ne
    simpa [hcard] using hclique.card_le_chromaticNumber
  exact le_antisymm hle hge

/-! ### Explicit chromatic bounds on Möbius graphs and necessity for recurrence -/

/-- If `1 < α < β` and `R_{a,b,c,d} ⊆ S_{α,β}`, then
`χ(G_{a,b,c,d}) ≤ ⌈log(α * β) / log α⌉`. -/
theorem chromaticNumber_mobiusGraph_le_of_ne {a c : ℕ+} {b d : ℤ}
    {α β : ℝ} (hα : 1 < α) (hαβ : α < β) (hsub : mobiusSet a b c d ⊆ archimedeanSet α β) :
    (mobiusGraph a b c d).chromaticNumber ≤
      ((Nat.ceil (Real.log (α * β) / Real.log α) : ℕ) : ℕ∞) := by
  have hle_graph : mobiusGraph a b c d ≤ archimedeanGraph α β := by
    rw [mobiusGraph_def, archimedeanGraph_def]
    exact ratioGraph_mono hsub
  exact (SimpleGraph.chromaticNumber_mono _ hle_graph).trans
    (chromaticNumber_archimedeanGraph_le hα hαβ)

private lemma exists_prime_decomp_int {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    ∃ A : ℤ, ¬(p : ℤ) ∣ A ∧ z = (p : ℤ) ^ (padicValInt p z) * A := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  let _ := hpFact
  have hdvd : (p : ℤ) ^ (padicValInt p z) ∣ z := padicValInt_dvd z
  obtain ⟨A, hA⟩ := hdvd
  refine ⟨A, ?_, hA⟩
  intro hpdvd
  obtain ⟨B, rfl⟩ := hpdvd
  have hdvd_succ : (p : ℤ) ^ (padicValInt p z + 1) ∣ z := by
    refine ⟨B, ?_⟩
    nth_rw 1 [hA]
    rw [pow_succ]
    ring
  rcases (padicValInt_dvd_iff (p := p) (padicValInt p z + 1) z).mp hdvd_succ with hz0 | hle
  · exact hz hz0
  · omega

private lemma emultiplicity_int_lt_ne_zero {p : ℕ} {z : ℤ} {M : ℕ∞}
    (hlt : emultiplicity (p : ℤ) z < M) : z ≠ 0 := by
  intro hz
  subst hz
  simp at hlt

/-- If `a = c`, `v_p(a) > max(v_p(b), v_p(d))`, and `v_p(b) = v_p(d)`, then
`χ(G_{a,b,a,d}) ≤ p ^ {v_p(b - d)} * (p - 1)`. -/
theorem chromaticNumber_mobiusGraph_le_of_eq_of_eq_val {a : ℕ+} {b d : ℤ} {p : ℕ}
    (hp : p.Prime)
    (hlt : max (emultiplicity (p : ℤ) b) (emultiplicity (p : ℤ) d) <
      emultiplicity (p : ℤ) (a : ℤ))
    (heq : emultiplicity (p : ℤ) b = emultiplicity (p : ℤ) d) :
    (mobiusGraph a b a d).chromaticNumber ≤
      ((p ^ (padicValInt p (b - d)) * (p - 1) : ℕ) : ℕ∞) := by
  by_cases hbd : b = d
  · subst hbd
    have hempty : mobiusSet a b a b = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty, mobiusSet_nonempty_iff]
      simp
    have hcol : (mobiusGraph a b a b).Coloring (Fin 1) :=
      SimpleGraph.Coloring.mk (fun _ ↦ 0) (fun hadj _ ↦ by
        rw [mobiusGraph_adj] at hadj
        rcases hadj.2 with h1 | h2
        · rw [hempty] at h1; exact h1
        · rw [hempty] at h2; exact h2)
    have hle1 : (mobiusGraph a b a b).chromaticNumber ≤ 1 := by
      simpa [Fintype.card_fin] using hcol.colorable.chromaticNumber_le
    have h1_le : (1 : ℕ) ≤ p ^ (padicValInt p (b - b)) * (p - 1) := by
      have hp2 : 2 ≤ p := hp.two_le
      have hpos : 0 < p ^ (padicValInt p (b - b)) := pow_pos hp.pos _
      exact Nat.mul_pos hpos (by omega)
    exact hle1.trans (by exact_mod_cast h1_le)
  have hpFact : Fact p.Prime := ⟨hp⟩
  let _ := hpFact
  have hb_ne : b ≠ 0 := emultiplicity_int_lt_ne_zero (lt_of_le_of_lt (le_max_left _ _) hlt)
  have hd_ne : d ≠ 0 := emultiplicity_int_lt_ne_zero (lt_of_le_of_lt (le_max_right _ _) hlt)
  have ha_ne : (a : ℤ) ≠ 0 := by exact_mod_cast a.ne_zero
  let α : ℕ := padicValInt p a
  let β : ℕ := padicValInt p b
  let δ : ℕ := padicValInt p d
  have hβ_eq_δ : β = δ := by
    have hcoe : (β : ℕ∞) = (δ : ℕ∞) := by
      dsimp [β, δ]
      rw [← emultiplicity_int_of_ne_zero hp hb_ne, ← emultiplicity_int_of_ne_zero hp hd_ne, heq]
    exact Nat.cast_injective hcoe
  have hβ_lt_α : β < α := by
    have hcoe : (β : ℕ∞) < (α : ℕ∞) := by
      dsimp [α, β]
      rw [← emultiplicity_int_of_ne_zero hp hb_ne, ← emultiplicity_int_of_ne_zero hp ha_ne]
      exact lt_of_le_of_lt (le_max_left _ _) hlt
    exact Nat.cast_lt.mp hcoe
  obtain ⟨A, hAp, ha_decomp⟩ := exists_prime_decomp_int hp ha_ne
  obtain ⟨B, hBp, hb_decomp⟩ := exists_prime_decomp_int hp hb_ne
  obtain ⟨D, hDp, hd_decomp⟩ := exists_prime_decomp_int hp hd_ne
  let k : ℕ := padicValInt p (b - d)
  have hsub : mobiusSet a b a d ⊆ nonArchimedeanSet p k := by
    intro r hr
    rcases (mem_mobiusSet_iff_exists a b a d r).mp hr with ⟨hr0, hr1, n, rfl⟩
    have hden_ne : (a : ℚ) * n + d ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hr0
      exact lt_irrefl 0 hr0
    have hnum_ne : (a : ℚ) * n + b ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hr0
      exact lt_irrefl 0 hr0
    have hnumZ_ne : (p : ℤ) ^ (α - β) * A * n + B ≠ 0 := by
      intro h0
      apply hnum_ne
      have hmul_eq : (a : ℤ) * n + b = (p : ℤ) ^ β * ((p : ℤ) ^ (α - β) * A * n + B) := by
        have ha_eq : (a : ℤ) = (p : ℤ) ^ β * ((p : ℤ) ^ (α - β) * A) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hβ_lt_α.le]
          exact ha_decomp
        rw [ha_eq, hb_decomp]
        ring
      have h0' : (a : ℤ) * n + b = 0 := by rw [hmul_eq, h0, mul_zero]
      exact_mod_cast h0'
    have hdenZ_ne : (p : ℤ) ^ (α - β) * A * n + D ≠ 0 := by
      intro h0
      apply hden_ne
      have hmul_eq : (a : ℤ) * n + d = (p : ℤ) ^ β * ((p : ℤ) ^ (α - β) * A * n + D) := by
        have ha_eq : (a : ℤ) = (p : ℤ) ^ β * ((p : ℤ) ^ (α - β) * A) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hβ_lt_α.le]
          exact ha_decomp
        rw [ha_eq, hd_decomp, hβ_eq_δ]
        ring
      have h0' : (a : ℤ) * n + d = 0 := by rw [hmul_eq, h0, mul_zero]
      exact_mod_cast h0'
    have hnum_pndvd : ¬(p : ℤ) ∣ ((p : ℤ) ^ (α - β) * A * n + B) := by
      intro hdvd
      have hpdvd_pow : (p : ℤ) ∣ (p : ℤ) ^ (α - β) * A * n := by
        have h1 : (p : ℤ) ∣ (p : ℤ) ^ (α - β) := dvd_pow_self _ (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 A) n
      exact hBp ((Int.dvd_add_right hpdvd_pow).mp hdvd)
    have hden_pndvd : ¬(p : ℤ) ∣ ((p : ℤ) ^ (α - β) * A * n + D) := by
      intro hdvd
      have hpdvd_pow : (p : ℤ) ∣ (p : ℤ) ^ (α - β) * A * n := by
        have h1 : (p : ℤ) ∣ (p : ℤ) ^ (α - β) := dvd_pow_self _ (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 A) n
      exact hDp ((Int.dvd_add_right hpdvd_pow).mp hdvd)
    have hratio_eq :
        (((a : ℚ) * n + b) / ((a : ℚ) * n + d)) =
          (((p : ℤ) ^ (α - β) * A * n + B : ℤ) : ℚ) /
            (((p : ℤ) ^ (α - β) * A * n + D : ℤ) : ℚ) := by
      have hp_ne : (p : ℚ) ^ β ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hnum_fact :
          (a : ℚ) * n + b =
            (p : ℚ) ^ β * (((p : ℤ) ^ (α - β) * A * n + B : ℤ) : ℚ) := by
        have hZ : (a : ℤ) * n + b = (p : ℤ) ^ β * ((p : ℤ) ^ (α - β) * A * n + B) := by
          have ha_eq : (a : ℤ) = (p : ℤ) ^ β * ((p : ℤ) ^ (α - β) * A) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hβ_lt_α.le]
            exact ha_decomp
          rw [ha_eq, hb_decomp]
          ring
        exact_mod_cast hZ
      have hden_fact :
          (a : ℚ) * n + d =
            (p : ℚ) ^ β * (((p : ℤ) ^ (α - β) * A * n + D : ℤ) : ℚ) := by
        have hZ : (a : ℤ) * n + d = (p : ℤ) ^ β * ((p : ℤ) ^ (α - β) * A * n + D) := by
          have ha_eq : (a : ℤ) = (p : ℤ) ^ β * ((p : ℤ) ^ (α - β) * A) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hβ_lt_α.le]
            exact ha_decomp
          have hdZ : d = (p : ℤ) ^ β * D := by rw [hβ_eq_δ]; exact hd_decomp
          rw [ha_eq, hdZ]
          ring
        exact_mod_cast hZ
      rw [hnum_fact, hden_fact, mul_div_mul_left _ _ hp_ne]
    have hv0 : enatPadicValRat p (((a : ℚ) * n + b) / ((a : ℚ) * n + d)) = 0 := by
      rw [hratio_eq, enatPadicValRat_of_ne_zero p
        (div_ne_zero (by exact_mod_cast hnumZ_ne) (by exact_mod_cast hdenZ_ne)),
        padicValRat.div (by exact_mod_cast hnumZ_ne) (by exact_mod_cast hdenZ_ne),
        padicValRat.of_int, padicValRat.of_int,
        padicValInt.eq_zero_of_not_dvd hnum_pndvd,
        padicValInt.eq_zero_of_not_dvd hden_pndvd, sub_self]
      rfl
    have hsub1_eq :
        (((a : ℚ) * n + b) / ((a : ℚ) * n + d)) - 1 =
          ((B - D : ℤ) : ℚ) / (((p : ℤ) ^ (α - β) * A * n + D : ℤ) : ℚ) := by
      rw [hratio_eq]
      have hdenZ_neQ : (((p : ℤ) ^ (α - β) * A * n + D : ℤ) : ℚ) ≠ 0 := by
        exact_mod_cast hdenZ_ne
      field_simp [hdenZ_neQ]
      push_cast
      ring
    have hBD_ne : B - D ≠ 0 := by
      intro h0
      have hBD : B = D := sub_eq_zero.mp h0
      apply hbd
      have hdZ : d = (p : ℤ) ^ β * D := by rw [hβ_eq_δ]; exact hd_decomp
      rw [hb_decomp, hdZ, hBD]
    have hsub1_ne : (((a : ℚ) * n + b) / ((a : ℚ) * n + d)) - 1 ≠ 0 := sub_ne_zero.mpr hr1
    have hval_sub1 :
        padicValRat p ((((a : ℚ) * n + b) / ((a : ℚ) * n + d)) - 1) =
          (padicValInt p (B - D) : ℤ) := by
      rw [hsub1_eq, padicValRat.div (by exact_mod_cast hBD_ne) (by exact_mod_cast hdenZ_ne),
        padicValRat.of_int, padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hden_pndvd,
        Nat.cast_zero, sub_zero]
    have hBD_le : padicValInt p (B - D) ≤ k := by
      dsimp [k]
      have hbd_decomp : b - d = (p : ℤ) ^ β * (B - D) := by
        have hdZ : d = (p : ℤ) ^ β * D := by rw [hβ_eq_δ]; exact hd_decomp
        rw [hb_decomp, hdZ]
        ring
      have hbd_ne : b - d ≠ 0 := sub_ne_zero.mpr hbd
      have hp_pow_ne : (p : ℤ) ^ β ≠ 0 := pow_ne_zero β (by exact_mod_cast hp.ne_zero)
      rw [hbd_decomp, padicValInt.mul hp_pow_ne hBD_ne]
      exact Nat.le_add_left _ _
    refine ⟨hr0, hv0, (padicValInt p (B - D) : ℤ), ?_, by exact_mod_cast hBD_le⟩
    rw [enatPadicValRat_of_ne_zero p hsub1_ne, hval_sub1]
  have hle_graph : mobiusGraph a b a d ≤ nonArchimedeanGraph p k := by
    rw [mobiusGraph_def, nonArchimedeanGraph_def]
    exact ratioGraph_mono hsub
  exact (SimpleGraph.chromaticNumber_mono _ hle_graph).trans
    (chromaticNumber_nonArchimedeanGraph_le hp k)

/-- If `a = c`, `v_p(a) > max(v_p(b), v_p(d))`, and `v_p(b) ≠ v_p(d)`, then
`χ(G_{a,b,a,d}) = 2`. -/
theorem chromaticNumber_mobiusGraph_eq_two_of_eq_of_ne_val {a : ℕ+} {b d : ℤ} {p : ℕ}
    (hp : p.Prime)
    (hlt : max (emultiplicity (p : ℤ) b) (emultiplicity (p : ℤ) d) <
      emultiplicity (p : ℤ) (a : ℤ))
    (hne : emultiplicity (p : ℤ) b ≠ emultiplicity (p : ℤ) d) :
    (mobiusGraph a b a d).chromaticNumber = 2 := by
  have hpFact : Fact p.Prime := ⟨hp⟩
  let _ := hpFact
  have hbd : b ≠ d := fun h ↦ hne (congrArg (emultiplicity (p : ℤ)) h)
  have hle : (mobiusGraph a b a d).chromaticNumber ≤ 2 := by
    wlog hlt_val : emultiplicity (p : ℤ) d < emultiplicity (p : ℤ) b generalizing b d
    · have hlt' : max (emultiplicity (p : ℤ) d) (emultiplicity (p : ℤ) b) <
          emultiplicity (p : ℤ) (a : ℤ) := by
        simpa [max_comm] using hlt
      have hne' : emultiplicity (p : ℤ) d ≠ emultiplicity (p : ℤ) b := hne.symm
      have hlt_val' : emultiplicity (p : ℤ) b < emultiplicity (p : ℤ) d :=
        lt_of_le_of_ne (le_of_not_gt hlt_val) hne
      rw [mobiusGraph_swap_bd]
      exact this hlt' hne' hbd.symm hlt_val'
    have hb_ne : b ≠ 0 := emultiplicity_int_lt_ne_zero (lt_of_le_of_lt (le_max_left _ _) hlt)
    have hd_ne : d ≠ 0 := emultiplicity_int_lt_ne_zero (lt_of_le_of_lt (le_max_right _ _) hlt)
    have ha_ne : (a : ℤ) ≠ 0 := by exact_mod_cast a.ne_zero
    let α : ℕ := padicValInt p a
    let β : ℕ := padicValInt p b
    let δ : ℕ := padicValInt p d
    have hδ_lt_α : δ < α := by
      have hcoe : (δ : ℕ∞) < (α : ℕ∞) := by
        dsimp [α, δ]
        rw [← emultiplicity_int_of_ne_zero hp hd_ne, ← emultiplicity_int_of_ne_zero hp ha_ne]
        exact lt_of_le_of_lt (le_max_right _ _) hlt
      exact Nat.cast_lt.mp hcoe
    have hβ_lt_α : β < α := by
      have hcoe : (β : ℕ∞) < (α : ℕ∞) := by
        dsimp [α, β]
        rw [← emultiplicity_int_of_ne_zero hp hb_ne, ← emultiplicity_int_of_ne_zero hp ha_ne]
        exact lt_of_le_of_lt (le_max_left _ _) hlt
      exact Nat.cast_lt.mp hcoe
    have hδ_lt_β : δ < β := by
      have hcoe : (δ : ℕ∞) < (β : ℕ∞) := by
        dsimp [δ, β]
        rw [← emultiplicity_int_of_ne_zero hp hd_ne, ← emultiplicity_int_of_ne_zero hp hb_ne]
        exact hlt_val
      exact Nat.cast_lt.mp hcoe
    obtain ⟨A, hAp, ha_decomp⟩ := exists_prime_decomp_int hp ha_ne
    obtain ⟨B, hBp, hb_decomp⟩ := exists_prime_decomp_int hp hb_ne
    obtain ⟨D, hDp, hd_decomp⟩ := exists_prime_decomp_int hp hd_ne
    let k : ℕ := β - δ
    have hk : 1 ≤ k := Nat.sub_pos_of_lt hδ_lt_β
    have hsub : mobiusSet a b a d ⊆ nonArchimedeanShiftSet p k := by
      intro r hr
      rcases (mem_mobiusSet_iff_exists a b a d r).mp hr with ⟨hr0, hr1, n, rfl⟩
      have hden_ne : (a : ℚ) * n + d ≠ 0 := by
        intro h0
        rw [h0, div_zero] at hr0
        exact lt_irrefl 0 hr0
      have hnum_ne : (a : ℚ) * n + b ≠ 0 := by
        intro h0
        rw [h0, zero_div] at hr0
        exact lt_irrefl 0 hr0
      have hnumZ_ne : (p : ℤ) ^ (α - β) * A * n + B ≠ 0 := by
        intro h0
        apply hnum_ne
        have hmul_eq : (a : ℤ) * n + b =
            (p : ℤ) ^ β * ((p : ℤ) ^ (α - β) * A * n + B) := by
          have ha_eq : (a : ℤ) =
              (p : ℤ) ^ β * ((p : ℤ) ^ (α - β) * A) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hβ_lt_α.le]
            exact ha_decomp
          rw [ha_eq, hb_decomp]
          ring
        have h0' : (a : ℤ) * n + b = 0 := by rw [hmul_eq, h0, mul_zero]
        exact_mod_cast h0'
      have hdenZ_ne : (p : ℤ) ^ (α - δ) * A * n + D ≠ 0 := by
        intro h0
        apply hden_ne
        have hmul_eq : (a : ℤ) * n + d = (p : ℤ) ^ δ * ((p : ℤ) ^ (α - δ) * A * n + D) := by
          have ha_eq : (a : ℤ) = (p : ℤ) ^ δ * ((p : ℤ) ^ (α - δ) * A) := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hδ_lt_α.le]
            exact ha_decomp
          rw [ha_eq, hd_decomp]
          ring
        have h0' : (a : ℤ) * n + d = 0 := by rw [hmul_eq, h0, mul_zero]
        exact_mod_cast h0'
      have hnum_pndvd : ¬(p : ℤ) ∣ ((p : ℤ) ^ (α - β) * A * n + B) := by
        intro hdvd
        have hpdvd_pow : (p : ℤ) ∣ (p : ℤ) ^ (α - β) * A * n := by
          have h1 : (p : ℤ) ∣ (p : ℤ) ^ (α - β) := dvd_pow_self _ (by omega)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 A) n
        exact hBp ((Int.dvd_add_right hpdvd_pow).mp hdvd)
      have hden_pndvd : ¬(p : ℤ) ∣ ((p : ℤ) ^ (α - δ) * A * n + D) := by
        intro hdvd
        have hpdvd_pow : (p : ℤ) ∣ (p : ℤ) ^ (α - δ) * A * n := by
          have h1 : (p : ℤ) ∣ (p : ℤ) ^ (α - δ) := dvd_pow_self _ (by omega)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 A) n
        exact hDp ((Int.dvd_add_right hpdvd_pow).mp hdvd)
      have hratio_eq :
          (((a : ℚ) * n + b) / ((a : ℚ) * n + d)) =
            ((p : ℚ) ^ k * (((p : ℤ) ^ (α - β) * A * n + B : ℤ) : ℚ)) /
              (((p : ℤ) ^ (α - δ) * A * n + D : ℤ) : ℚ) := by
        have hp_ne : (p : ℚ) ^ δ ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
        have hnum_fact :
            (a : ℚ) * n + b =
              (p : ℚ) ^ δ * ((p : ℚ) ^ k *
                (((p : ℤ) ^ (α - β) * A * n + B : ℤ) : ℚ)) := by
          have hZ : (a : ℤ) * n + b =
              (p : ℤ) ^ δ * ((p : ℤ) ^ k * ((p : ℤ) ^ (α - β) * A * n + B)) := by
            have ha_eq : (a : ℤ) =
                (p : ℤ) ^ δ * ((p : ℤ) ^ k * ((p : ℤ) ^ (α - β) * A)) := by
              rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
              have hsum_exp : δ + k + (α - β) = α := by dsimp [k]; omega
              rw [hsum_exp]
              exact ha_decomp
            have hb_eq : b = (p : ℤ) ^ δ * ((p : ℤ) ^ k * B) := by
              rw [← mul_assoc, ← pow_add]
              have hsum_exp : δ + k = β := by dsimp [k]; omega
              rw [hsum_exp]
              exact hb_decomp
            rw [ha_eq, hb_eq]
            ring
          exact_mod_cast hZ
        have hden_fact :
            (a : ℚ) * n + d =
              (p : ℚ) ^ δ * (((p : ℤ) ^ (α - δ) * A * n + D : ℤ) : ℚ) := by
          have hZ : (a : ℤ) * n + d = (p : ℤ) ^ δ * ((p : ℤ) ^ (α - δ) * A * n + D) := by
            have ha_eq : (a : ℤ) = (p : ℤ) ^ δ * ((p : ℤ) ^ (α - δ) * A) := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hδ_lt_α.le]
              exact ha_decomp
            rw [ha_eq, hd_decomp]
            ring
          exact_mod_cast hZ
        rw [hnum_fact, hden_fact, mul_div_mul_left _ _ hp_ne]
      have hrat_ne : (((a : ℚ) * n + b) / ((a : ℚ) * n + d)) ≠ 0 := hr0.ne'
      refine ⟨hr0, (k : ℤ), ?_, by simp⟩
      rw [hratio_eq, enatPadicValRat_of_ne_zero p (by rw [← hratio_eq]; exact hrat_ne)]
      have hp_pow_neQ : (p : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have hnumZ_neQ : (((p : ℤ) ^ (α - β) * A * n + B : ℤ) : ℚ) ≠ 0 := by
        exact_mod_cast hnumZ_ne
      have hdenZ_neQ : (((p : ℤ) ^ (α - δ) * A * n + D : ℤ) : ℚ) ≠ 0 := by
        exact_mod_cast hdenZ_ne
      rw [padicValRat.div (mul_ne_zero hp_pow_neQ hnumZ_neQ) hdenZ_neQ,
        padicValRat.mul hp_pow_neQ hnumZ_neQ, padicValRat.pow, padicValRat.of_nat,
        Nat.Prime.multiplicity_self, padicValRat.of_int, padicValRat.of_int,
        padicValInt.eq_zero_of_not_dvd hnum_pndvd, padicValInt.eq_zero_of_not_dvd hden_pndvd]
      simp
    have hle_graph : mobiusGraph a b a d ≤ nonArchimedeanShiftGraph p k := by
      rw [mobiusGraph_def, nonArchimedeanShiftGraph_def]
      exact ratioGraph_mono hsub
    exact (SimpleGraph.chromaticNumber_mono _ hle_graph).trans
      (chromaticNumber_nonArchimedeanShiftGraph_eq_two hp hk).le
  have hge : 2 ≤ (mobiusGraph a b a d).chromaticNumber := by
    have hne_set : (mobiusSet a b a d).Nonempty := (mobiusSet_nonempty_iff a a b d).mpr (Or.inr hbd)
    rcases hne_set with ⟨r, hr⟩
    have hr_pos : 0 < r := (mobiusSet_subset a b a d hr).1
    obtain ⟨m, n, hmn_ne, hrat⟩ : ∃ m n : ℕ+, m ≠ n ∧ (m : ℚ) / n = r := by
      have hm_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
      have hn_pos : 0 < r.den := r.den_pos
      let mPN : ℕ+ := ⟨r.num.toNat, by omega⟩
      let nPN : ℕ+ := ⟨r.den, hn_pos⟩
      have hm_coe : (mPN : ℤ) = r.num := Int.toNat_of_nonneg hm_pos.le
      refine ⟨mPN, nPN, ?_, ?_⟩
      · intro heq
        have hnum_eq : r.num = r.den := by
          have h1 : (mPN : ℕ) = (nPN : ℕ) := congrArg (fun x : ℕ+ ↦ (x : ℕ)) heq
          have h2 : (mPN : ℤ) = (nPN : ℤ) := by exact_mod_cast h1
          rw [hm_coe] at h2
          exact h2
        apply (mobiusSet_subset a b a d hr).2
        have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
        have hnum_coeQ : (r.num : ℚ) = (r.den : ℚ) := by exact_mod_cast hnum_eq
        rw [← Rat.num_div_den r, hnum_coeQ, div_self hden_ne]
      · have hmQ : (mPN : ℚ) = r.num := by exact_mod_cast hm_coe
        have hnQ : (nPN : ℚ) = r.den := rfl
        rw [hmQ, hnQ]
        exact Rat.num_div_den r
    have hadj : (mobiusGraph a b a d).Adj m n := by
      rw [mobiusGraph_adj]
      exact ⟨hmn_ne, Or.inl (hrat ▸ hr)⟩
    have hclique : (mobiusGraph a b a d).IsClique ({m, n} : Finset ℕ+) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · exact hadj
      · exact hadj.symm
      · exact False.elim (hxy rfl)
    have hcard : ({m, n} : Finset ℕ+).card = 2 := Finset.card_pair hmn_ne
    simpa [hcard] using hclique.card_le_chromaticNumber
  exact le_antisymm hle hge

/-- If `R_{a,b,c,d}` is a set of topological multiplicative recurrence, then `a = c` and
`a ∣ lcm(b, d)`. -/
theorem IsTopMultRecurrent.eq_and_dvd_lcm_of_mobiusSet {a c : ℕ+} {b d : ℤ}
    (h : IsTopMultRecurrent (mobiusSet a b c d)) :
    a = c ∧ (a : ℤ) ∣ (Int.lcm b d : ℤ) := by
  have htop : (mobiusGraph a b c d).chromaticNumber = ⊤ := by
    rw [mobiusGraph_def]
    exact (isTopMultRecurrent_iff_chromaticNumber_eq_top (mobiusSet_subset a b c d)).mp h
  have hac : a = c := by
    by_contra hne
    obtain ⟨α, β, hα, hαβ, hsub⟩ := exists_archimedeanSet_superset_of_ne (b := b) (d := d) hne
    have hle := chromaticNumber_mobiusGraph_le_of_ne hα hαβ hsub
    rw [htop] at hle
    exact (ENat.natCast_lt_top _).not_ge hle
  subst hac
  refine ⟨rfl, ?_⟩
  by_contra hndvd
  obtain ⟨p, hp, hlt⟩ := (not_dvd_int_lcm_iff_exists_prime_lt a b d).mp hndvd
  by_cases heq : emultiplicity (p : ℤ) b = emultiplicity (p : ℤ) d
  · have hle := chromaticNumber_mobiusGraph_le_of_eq_of_eq_val hp hlt heq
    rw [htop] at hle
    exact (ENat.natCast_lt_top _).not_ge hle
  · have heq2 := chromaticNumber_mobiusGraph_eq_two_of_eq_of_ne_val hp hlt heq
    rw [htop] at heq2
    exact ENat.top_ne_natCast 2 heq2

end Papers.arxiv_2409_12936
