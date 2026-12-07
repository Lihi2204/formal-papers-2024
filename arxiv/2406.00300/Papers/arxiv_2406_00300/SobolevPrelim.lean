module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parsa Moradi, Behrooz Tahmasebi, Mohammad
   Ali Maddah-Ali, "Coded Computing for Resilient Distributed Computing: A Learning-Theoretic
   Framework", arXiv:2406.00300 (v3), https://arxiv.org/abs/2406.00300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.Analysis.Sobolev.IntervalInterpolation
public import Papers.arxiv_2406_00300.Defs

/-!
# Straggler Knot-Gap Bounds and Appendix A.1 Sobolev Preliminaries

Formalizes the worker and surviving-worker knot-mesh gap bounds and Appendix A.1: classical and
Kimeldorf--Wahba Sobolev norms, Leoni's interval Sobolev interpolation inequalities (Theorem 5 and
Corollaries 1--3), explicit two-sided Sobolev norm equivalence constants (Lemma 1 and
Corollaries 4--5), and the reproducing kernel Hilbert space structure and Taylor--Peano kernel
formula on `(a, b)` (Proposition 2).

## Source correspondence
`neurips_2024.tex` (`arXiv:2406.00300v3`):
* `\label{eq:max_dist_st}`, `\label{eq:delta_max_stset}`: `betaExtKnot`, `betaDeltaMax`,
  `betaDeltaMin`, `subBetaDeltaMax`, `subBetaDeltaMin`, `subBetaDeltaMax_le`,
  `betaDeltaMin_le_subBetaDeltaMin`, `subBetaMeshRatio_le`, `betaDeltaMin_lt_two_div_sub_one`,
  `betaDeltaMin_le_four_div`, `betaDeltaMax_le_four_mul_div`, `subBetaDeltaMax_le_four_mul_div`,
  `subBetaDeltaMax_le_four_mul_div_sub`.
* `\label{app:sobolev}`, `\label{eq:sob:kernel}`: `sobolevNormLp`, `sobolevNormTop`,
  `sobolevZeroNormLp`, `sobolevZeroNormTop`, `kimeldorfWahbaNormLp`, `thm5_leoni_interp`,
  `cor1_leoni_l2_infty`, `cor2_leoni_sub_min`, `isIntervalACOn_intervalH2`,
  `isIntervalACOn_scalar_intervalH2`, `cor3_w22_interp`, `lem1_norm_equiv`,
  `cor4_norm_equiv_unit`, `cor5_norm_equiv_vec`, `prop2_sobolev_rkhs`,
  `prop2_sobolev_kernel_formula`.

## Formalization Notes
* For `N ≥ 2` knots in `(-1, 1)`, `Δ_min < 2 / (N - 1) ≤ 4 / N` (e.g. `N = 2`, `β = (-0.9, 0.9)`
  has `Δ_min = 1.8 > 2 / 2`); using `4 / N` yields `Δ_max ≤ 4 B / N` (`J = 4 B`).
* On `(a, b)` with left-endpoint jets, the polynomial part of
  `\label{eq:sob:kernel}` is `∑_{j < m} (t - a)^j (s - a)^j / (j!)^2` (`a = 0` gives `t^j s^j`).
-/

public section
noncomputable section
namespace Papers.arxiv_2406_00300

open MeasureTheory Set SmoothingSpline intervalIntegral
open scoped ENNReal NNReal InnerProductSpace

/-! ### 1. Worker and Surviving-Worker Knot-Gap Bounds -/

/-- Extended worker knots `(-1, β_0, …, β_{N-1}, 1)` on `[-1, 1]`. -/
def betaExtKnot {N : ℕ} (β : Fin N → ℝ) (i : Fin (N + 2)) : ℝ :=
  if i.1 = 0 then -1 else if h : i.1 - 1 < N then β ⟨i.1 - 1, h⟩ else 1
/-- Maximum consecutive worker knot gap `Δ_max`. -/
def betaDeltaMax {N : ℕ} (β : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦
    betaExtKnot β i.succ - betaExtKnot β i.castSucc
/-- Minimum consecutive interior worker knot gap `Δ_min`. -/
def betaDeltaMin {N : ℕ} (β : Fin N → ℝ) : ℝ :=
  if h : 2 ≤ N then have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
    Finset.univ.inf' Finset.univ_nonempty fun i : Fin (N - 1) ↦
      β ⟨i.1 + 1, by omega⟩ - β ⟨i.1, by omega⟩ else 0
/-- Surviving-worker maximum knot gap `Δ_max^ℱ`. -/
def subBetaDeltaMax {N : ℕ} (β : Fin N → ℝ) (A : Finset (Fin N)) : ℝ := betaDeltaMax (subKnots β A)
/-- Surviving-worker minimum interior knot gap `Δ_min^ℱ`. -/
def subBetaDeltaMin {N : ℕ} (β : Fin N → ℝ) (A : Finset (Fin N)) : ℝ := betaDeltaMin (subKnots β A)

theorem betaExtKnot_def {N : ℕ} (β : Fin N → ℝ) (i : Fin (N + 2)) :
    betaExtKnot β i =
      if i.1 = 0 then -1 else if h : i.1 - 1 < N then β ⟨i.1 - 1, h⟩ else 1 := by rfl
theorem betaDeltaMax_def {N : ℕ} (β : Fin N → ℝ) :
    betaDeltaMax β = Finset.univ.sup' Finset.univ_nonempty fun i : Fin (N + 1) ↦
      betaExtKnot β i.succ - betaExtKnot β i.castSucc := by rfl
theorem betaDeltaMin_def {N : ℕ} (β : Fin N → ℝ) :
    betaDeltaMin β = if h : 2 ≤ N then have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin (N - 1) ↦
        β ⟨i.1 + 1, by omega⟩ - β ⟨i.1, by omega⟩ else 0 := by rfl
theorem subBetaDeltaMax_def {N : ℕ} (β : Fin N → ℝ) (A : Finset (Fin N)) :
    subBetaDeltaMax β A = betaDeltaMax (subKnots β A) := by rfl
theorem subBetaDeltaMin_def {N : ℕ} (β : Fin N → ℝ) (A : Finset (Fin N)) :
    subBetaDeltaMin β A = betaDeltaMin (subKnots β A) := by rfl

section KnotGapBounds
variable {N S : ℕ} {β : Fin N → ℝ}

private lemma betaExtKnot_zero (β : Fin N → ℝ) : betaExtKnot β 0 = -1 := rfl
private lemma betaExtKnot_last (β : Fin N → ℝ) : betaExtKnot β ⟨N + 1, by omega⟩ = 1 := by
  simp [betaExtKnot]
private lemma betaExtKnot_succ_val (β : Fin N → ℝ) (k : Fin N) :
    betaExtKnot β ⟨k.1 + 1, by omega⟩ = β k := by
  simp [betaExtKnot]

private lemma strictMono_betaExtKnot (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) :
    StrictMono (betaExtKnot β) := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
  have hi_le : i.1 ≤ N := Nat.le_of_lt_succ i.2
  by_cases hi0 : i.1 = 0
  · have hi_eq : i.castSucc = 0 := Fin.ext hi0
    rw [hi_eq, betaExtKnot_zero]
    by_cases hN0 : N = 0
    · have hs_eq : i.succ = ⟨N + 1, by omega⟩ := Fin.ext (by simp [hi0, hN0])
      rw [hs_eq, betaExtKnot_last]; norm_num
    · have hs_eq : i.succ = ⟨(⟨0, by omega⟩ : Fin N).1 + 1, by omega⟩ := Fin.ext (by simp [hi0])
      rw [hs_eq, betaExtKnot_succ_val]; exact (hβ_mem ⟨0, by omega⟩).1
  · have hc_eq : i.castSucc = ⟨(⟨i.1 - 1, by omega⟩ : Fin N).1 + 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hc_eq, betaExtKnot_succ_val]
    by_cases hiN : i.1 < N
    · have hs_eq : i.succ = ⟨(⟨i.1, hiN⟩ : Fin N).1 + 1, by omega⟩ := Fin.ext rfl
      rw [hs_eq, betaExtKnot_succ_val]; exact hβ (Fin.mk_lt_mk.mpr (by omega))
    · have hs_eq : i.succ = ⟨N + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [hs_eq, betaExtKnot_last]; exact (hβ_mem _).2

/-- Positivity of `betaDeltaMax β` for strictly increasing knots in `(-1, 1)`. -/
theorem betaDeltaMax_pos (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) :
    0 < betaDeltaMax β :=
  (sub_pos.mpr ((strictMono_betaExtKnot hβ hβ_mem) (Fin.castSucc_lt_succ (i := 0)))).trans_le
    (Finset.le_sup' (fun i : Fin (N + 1) ↦ betaExtKnot β i.succ - betaExtKnot β i.castSucc)
      (Finset.mem_univ 0))

/-- Positivity of `betaDeltaMin β` for `2 ≤ N` strictly increasing knots. -/
theorem betaDeltaMin_pos (hβ : StrictMono β) (hN : 2 ≤ N) : 0 < betaDeltaMin β := by
  simp only [betaDeltaMin, hN, ↓reduceDIte]; let _ : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    sub_pos.mpr (hβ (Fin.mk_lt_mk.mpr (by omega)))

/-- `betaDeltaMin β ≤ betaDeltaMax β` for strictly increasing knots in `(-1, 1)`. -/
theorem betaDeltaMin_le_betaDeltaMax (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) :
    betaDeltaMin β ≤ betaDeltaMax β := by
  by_cases hN : 2 ≤ N
  · simp only [betaDeltaMin, hN, ↓reduceDIte]; let _ : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
    have hlo := Finset.inf'_le (fun i : Fin (N - 1) ↦ β ⟨i.1 + 1, by omega⟩ - β ⟨i.1, by omega⟩)
      (Finset.mem_univ ⟨0, by omega⟩)
    have hhi := Finset.le_sup' (fun i : Fin (N + 1) ↦
      betaExtKnot β i.succ - betaExtKnot β i.castSucc) (Finset.mem_univ ⟨1, by omega⟩)
    have h1N : 1 < N := by omega
    have h0N : 0 < N := by omega
    exact hlo.trans ((by simp [betaExtKnot, h1N, h0N] : β ⟨1, h1N⟩ - β ⟨0, h0N⟩ = _).trans_le hhi)
  · simp only [betaDeltaMin, hN, ↓reduceDIte]; exact (betaDeltaMax_pos hβ hβ_mem).le

private lemma strictMono_fin_dist {M K : ℕ} {f : Fin M → Fin K} (hf : StrictMono f)
    {a b : Fin M} (hab : a ≤ b) : (f a).1 + (b.1 - a.1) ≤ (f b).1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
  induction d generalizing a with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq; simp
  | succ d ih =>
    have ha1 : a.1 + 1 < M := by have := b.2; omega
    have hstep : (f a).1 < (f ⟨a.1 + 1, ha1⟩).1 := hf (Fin.mk_lt_mk.mpr (by omega))
    have hrec := ih (a := ⟨a.1 + 1, ha1⟩) (Fin.mk_le_mk.mpr (by simp; omega)) (by simp; omega)
    dsimp only at hrec; omega

private lemma betaExtKnot_sub_le_mul_deltaMax {p q : Fin (N + 2)} (hpq : p ≤ q) :
    betaExtKnot β q - betaExtKnot β p ≤ ((q.1 - p.1 : ℕ) : ℝ) * betaDeltaMax β := by
  let g : ℕ → ℝ := fun k ↦ if h : k < N + 2 then betaExtKnot β ⟨k, h⟩ else 0
  have hts := Finset.sum_range_sub (fun k ↦ g (p.1 + k)) (q.1 - p.1)
  simp only [Nat.add_zero, g, p.2, Nat.add_sub_of_le hpq, q.2, ↓reduceDIte] at hts; rw [← hts]
  refine (Finset.sum_le_sum (g := fun _ ↦ betaDeltaMax β) fun k hk ↦ ?_).trans_eq (by simp)
  rw [Finset.mem_range] at hk
  have hk1 : p.1 + k < N + 1 := by omega
  have h1 : p.1 + (k + 1) < N + 2 := by omega
  have h2 : p.1 + k < N + 2 := by omega
  have hEq : g (p.1 + (k + 1)) - g (p.1 + k) = betaExtKnot β (⟨p.1 + k, hk1⟩ : Fin _).succ -
      betaExtKnot β (⟨p.1 + k, hk1⟩ : Fin _).castSucc := by simp only [g, h1, h2]; rfl
  rw [hEq]; exact Finset.le_sup' (fun i : Fin (N + 1) ↦
    betaExtKnot β i.succ - betaExtKnot β i.castSucc) (Finset.mem_univ ⟨p.1 + k, hk1⟩)

/-- **Straggler maximum-gap bound** `Δ_max^ℱ ≤ (S + 1) Δ_max`. -/
theorem subBetaDeltaMax_le (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {A : Finset (Fin N)} (hcard : N - S ≤ A.card) :
    subBetaDeltaMax β A ≤ (S + 1 : ℝ) * betaDeltaMax β := by
  let emb : Fin (A.card + 2) → Fin (N + 2) := fun r ↦
    if r.1 = 0 then 0 else if hr : r.1 - 1 < A.card then
      ⟨(A.orderEmbOfFin rfl ⟨r.1 - 1, hr⟩).1 + 1, by omega⟩ else ⟨N + 1, by omega⟩
  have hemb_val : ∀ r, betaExtKnot (subKnots β A) r = betaExtKnot β (emb r) := fun r ↦ by
    by_cases hr0 : r.1 = 0
    · have h0 : r = 0 := Fin.ext hr0; subst h0; rfl
    · by_cases hrA : r.1 - 1 < A.card
      · have he_eq : emb r = ⟨(A.orderEmbOfFin rfl ⟨r.1 - 1, hrA⟩).1 + 1, by omega⟩ := by
          simp only [emb, hr0, ↓reduceIte, hrA, ↓reduceDIte]
        have hr_eq : r = ⟨(⟨r.1 - 1, hrA⟩ : Fin A.card).1 + 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [he_eq, betaExtKnot_succ_val]
        exact (congrArg (betaExtKnot (subKnots β A)) hr_eq).trans
          ((betaExtKnot_succ_val _ _).trans (subKnots_apply _ _ _))
      · have he_eq : emb r = ⟨N + 1, by omega⟩ := by
          simp only [emb, hr0, ↓reduceIte, hrA, ↓reduceDIte]
        have hr_eq : r = ⟨A.card + 1, by omega⟩ := Fin.ext (by simp; omega)
        rw [he_eq, betaExtKnot_last, hr_eq, betaExtKnot_last]
  have hemb_mono : StrictMono emb := Fin.strictMono_iff_lt_succ.mpr fun r ↦ by
    have hr_le : r.1 ≤ A.card := Nat.le_of_lt_succ r.2
    rw [Fin.lt_def]
    by_cases hr0 : r.1 = 0
    · have hc : (emb r.castSucc).1 = 0 := by
        simp only [emb, Fin.val_castSucc, hr0, ↓reduceIte, Fin.val_zero]
      rw [hc]
      by_cases hA0 : A.card = 0
      · have hs : (emb r.succ).1 = N + 1 := by
          have hs0 : r.succ.1 ≠ 0 := by simp
          have hsA : ¬(r.succ.1 - 1 < A.card) := by simp [hr0, hA0]
          simp only [emb, hs0, ↓reduceIte, hsA, ↓reduceDIte]
        rw [hs]; omega
      · have h0A : 0 < A.card := Nat.pos_of_ne_zero hA0
        have hs : (emb r.succ).1 = (A.orderEmbOfFin rfl ⟨0, h0A⟩).1 + 1 := by
          have hs0 : r.succ.1 ≠ 0 := by simp
          have hsA : r.succ.1 - 1 < A.card := by simp [hr0, h0A]
          simp only [emb, hs0, ↓reduceIte, hsA, ↓reduceDIte]
          exact congrArg (fun k : Fin A.card ↦ (A.orderEmbOfFin rfl k).1 + 1)
            (Fin.ext (by simp [hr0]))
        rw [hs]; omega
    · have hrA1 : r.1 - 1 < A.card := by omega
      have hc : (emb r.castSucc).1 = (A.orderEmbOfFin rfl ⟨r.1 - 1, hrA1⟩).1 + 1 := by
        simp only [emb, Fin.val_castSucc, hr0, ↓reduceIte, hrA1, ↓reduceDIte]
      rw [hc]
      by_cases hrA : r.1 < A.card
      · have hs : (emb r.succ).1 = (A.orderEmbOfFin rfl ⟨r.1, hrA⟩).1 + 1 := by
          have hs0 : r.succ.1 ≠ 0 := by simp
          have hsA : r.succ.1 - 1 < A.card := by simp [hrA]
          simp only [emb, hs0, ↓reduceIte, hsA, ↓reduceDIte]
          exact congrArg (fun k : Fin A.card ↦ (A.orderEmbOfFin rfl k).1 + 1) (Fin.ext (by simp))
        rw [hs]
        exact Nat.succ_lt_succ ((A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega)))
      · have hs : (emb r.succ).1 = N + 1 := by
          have hs0 : r.succ.1 ≠ 0 := by simp
          have hsA : ¬(r.succ.1 - 1 < A.card) := by simp; omega
          simp only [emb, hs0, ↓reduceIte, hsA, ↓reduceDIte]
        rw [hs]; exact Nat.succ_lt_succ (A.orderEmbOfFin rfl ⟨r.1 - 1, hrA1⟩).2
  refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦ ?_
  rw [hemb_val i.succ, hemb_val i.castSucc]
  have h1 := strictMono_fin_dist hemb_mono (Fin.zero_le i.castSucc)
  have h2 := strictMono_fin_dist hemb_mono (Fin.le_last i.succ)
  have h0 : (emb 0).1 = 0 := by simp [emb]
  have htop : (emb (Fin.last (A.card + 1))).1 = N + 1 := by simp [emb]
  have hlt : (emb i.castSucc).1 < (emb i.succ).1 := hemb_mono Fin.castSucc_lt_succ
  have hle_step : (emb i.succ).1 - (emb i.castSucc).1 ≤ S + 1 := by
    simp only [h0, htop, Fin.val_zero, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at h1 h2; omega
  exact (betaExtKnot_sub_le_mul_deltaMax (hemb_mono Fin.castSucc_lt_succ).le).trans <|
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle_step) (betaDeltaMax_pos hβ hβ_mem).le

/-- Surviving-worker minimum interior knot gap is at least `betaDeltaMin β` (`2 ≤ A.card`). -/
theorem betaDeltaMin_le_subBetaDeltaMin (hβ : StrictMono β) {A : Finset (Fin N)}
    (hA : 2 ≤ A.card) : betaDeltaMin β ≤ subBetaDeltaMin β A := by
  have hN : 2 ≤ N := hA.trans (by simpa using A.card_le_univ)
  simp only [subBetaDeltaMin, betaDeltaMin, hN, hA, ↓reduceDIte]
  let _ : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  let _ : Nonempty (Fin (A.card - 1)) := ⟨⟨0, by omega⟩⟩
  refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun r _ ↦ ?_
  set u := A.orderEmbOfFin rfl ⟨r.1, by omega⟩; set v := A.orderEmbOfFin rfl ⟨r.1 + 1, by omega⟩
  have huv : u < v := (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hvu : u.1 < v.1 := huv; have hvN : v.1 < N := v.2
  have hle1 : β ⟨u.1 + 1, by omega⟩ ≤ β v := hβ.monotone (Fin.le_def.mpr huv)
  have hinf := Finset.inf'_le (fun i : Fin (N - 1) ↦ β ⟨i.1 + 1, by omega⟩ - β ⟨i.1, by omega⟩)
    (Finset.mem_univ ⟨u.1, by omega⟩)
  rw [subKnots_apply, subKnots_apply]; dsimp only [u, v] at hle1 hinf ⊢; linarith

/-- Surviving-worker mesh-ratio bound `Δ_max^ℱ / Δ_min^ℱ ≤ (S + 1) B`. -/
theorem subBetaMeshRatio_le (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {A : Finset (Fin N)} (hcard : N - S ≤ A.card) (hA : 2 ≤ A.card) {B : ℝ}
    (hB : betaDeltaMax β / betaDeltaMin β ≤ B) :
    subBetaDeltaMax β A / subBetaDeltaMin β A ≤ (S + 1 : ℝ) * B := by
  have hmin_pos := betaDeltaMin_pos hβ (hA.trans (by simpa using A.card_le_univ))
  have hmax_nn := (betaDeltaMax_pos (strictMono_subKnots hβ A) (subKnots_mem_Ioo hβ_mem A)).le
  calc subBetaDeltaMax β A / subBetaDeltaMin β A ≤ subBetaDeltaMax β A / betaDeltaMin β :=
        div_le_div_of_nonneg_left hmax_nn hmin_pos (betaDeltaMin_le_subBetaDeltaMin hβ hA)
    _ ≤ ((S + 1 : ℝ) * betaDeltaMax β) / betaDeltaMin β :=
        div_le_div_of_nonneg_right (subBetaDeltaMax_le hβ hβ_mem hcard) hmin_pos.le
    _ = (S + 1 : ℝ) * (betaDeltaMax β / betaDeltaMin β) := mul_div_assoc _ _ _
    _ ≤ (S + 1 : ℝ) * B := mul_le_mul_of_nonneg_left hB (by positivity)

/-- Sharp interior minimum-gap upper bound `Δ_min < 2 / (N - 1)` for `2 ≤ N` knots in `(-1, 1)`. -/
theorem betaDeltaMin_lt_two_div_sub_one (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) (hN : 2 ≤ N) :
    betaDeltaMin β < 2 / ((N : ℝ) - 1) := by
  let g : ℕ → ℝ := fun k ↦ if hk : k < N then β ⟨k, hk⟩ else 0
  have htele := Finset.sum_range_sub g (N - 1)
  simp only [g, show 0 < N by omega, show N - 1 < N by omega, ↓reduceDIte] at htele
  have hsum : ((N - 1 : ℕ) : ℝ) * betaDeltaMin β ≤ β ⟨N - 1, by omega⟩ - β ⟨0, by omega⟩ := by
    rw [← htele, show ((N - 1 : ℕ) : ℝ) * betaDeltaMin β =
      ∑ _ ∈ Finset.range (N - 1), betaDeltaMin β by simp]
    refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    have h1 : k + 1 < N := by omega
    have h2 : k < N := by omega
    simp only [h1, h2, betaDeltaMin, hN, ↓reduceDIte]
    let _ : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
    exact Finset.inf'_le (fun i : Fin (N - 1) ↦ β ⟨i.1 + 1, by omega⟩ - β ⟨i.1, by omega⟩)
      (Finset.mem_univ ⟨k, hk⟩)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [lt_div_iff₀ (by linarith), mul_comm,
    ← show ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 by simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ N)]
  exact hsum.trans_lt (by linarith [(hβ_mem ⟨0, by omega⟩).1, (hβ_mem ⟨N - 1, by omega⟩).2])

/-- Uniform bound `Δ_min ≤ 4 / N` for worker knots in `(-1, 1)`. -/
theorem betaDeltaMin_le_four_div (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) :
    betaDeltaMin β ≤ 4 / (N : ℝ) := by
  by_cases hN : 2 ≤ N
  · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact (betaDeltaMin_lt_two_div_sub_one hβ_mem hN).le.trans
      ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith))
  · simp only [betaDeltaMin, hN, ↓reduceDIte]; positivity

/-- Quasi-uniform worker mesh upper bound `Δ_max ≤ 4 B / N` (`J = 4 B`). -/
theorem betaDeltaMax_le_four_mul_div (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    (hN : 2 ≤ N) {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B) :
    betaDeltaMax β ≤ 4 * B / (N : ℝ) := by
  have hmin_pos := betaDeltaMin_pos hβ hN
  have hB_nn := le_trans (div_nonneg (betaDeltaMax_pos hβ hβ_mem).le hmin_pos.le) hB
  calc betaDeltaMax β ≤ B * betaDeltaMin β := (div_le_iff₀ hmin_pos).mp hB
    _ ≤ B * (4 / (N : ℝ)) := mul_le_mul_of_nonneg_left (betaDeltaMin_le_four_div hβ_mem) hB_nn
    _ = 4 * B / (N : ℝ) := by ring

/-- Surviving-worker maximum-gap bound `Δ_max^ℱ ≤ 4 B (S + 1) / N`. -/
theorem subBetaDeltaMax_le_four_mul_div (hβ : StrictMono β) (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1)
    {A : Finset (Fin N)} (hcard : N - S ≤ A.card) (hA : 2 ≤ A.card) {B : ℝ}
    (hB : betaDeltaMax β / betaDeltaMin β ≤ B) :
    subBetaDeltaMax β A ≤ 4 * B * (S + 1 : ℝ) / (N : ℝ) := by
  have hN : 2 ≤ N := hA.trans (by simpa using A.card_le_univ)
  calc subBetaDeltaMax β A ≤ (S + 1 : ℝ) * betaDeltaMax β := subBetaDeltaMax_le hβ hβ_mem hcard
    _ ≤ (S + 1 : ℝ) * (4 * B / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (betaDeltaMax_le_four_mul_div hβ hβ_mem hN hB) (by positivity)
    _ = 4 * B * (S + 1 : ℝ) / (N : ℝ) := by ring

/-- Surviving-worker maximum-gap bound `Δ_max^ℱ ≤ 4 B (S + 1) / (N - S)`. -/
theorem subBetaDeltaMax_le_four_mul_div_sub (hβ : StrictMono β)
    (hβ_mem : ∀ n, β n ∈ Ioo (-1 : ℝ) 1) {A : Finset (Fin N)} (hcard : N - S ≤ A.card)
    (hA : 2 ≤ A.card) (hSN : S < N) {B : ℝ} (hB : betaDeltaMax β / betaDeltaMin β ≤ B) :
    subBetaDeltaMax β A ≤ 4 * B * (S + 1 : ℝ) / ((N - S : ℕ) : ℝ) := by
  have hN : 2 ≤ N := hA.trans (by simpa using A.card_le_univ)
  have hB_nn := le_trans (div_nonneg (betaDeltaMax_pos hβ hβ_mem).le (betaDeltaMin_pos hβ hN).le) hB
  exact (subBetaDeltaMax_le_four_mul_div hβ hβ_mem hcard hA hB).trans <|
    div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hSN))
      (by exact_mod_cast Nat.sub_le N S)
end KnotGapBounds

/-! ### 2. Appendix A.1 Sobolev Norms, Interpolation, Norm Equivalence, and RKHS Preliminaries -/

/-- Classical Sobolev `W^{m, p}((a, b); ℝ^M)` norm for `1 ≤ p < ∞`. -/
def sobolevNormLp (p : ℝ) (a b : ℝ) {m M : ℕ} (g : ℝ → Fin M → ℝ)
    (dg : Fin m → ℝ → Fin M → ℝ) : ℝ :=
  (MeasureTheory.vecLpNorm (ENNReal.ofReal p) a b g ^ p +
    ∑ i : Fin m, MeasureTheory.vecLpNorm (ENNReal.ofReal p) a b (dg i) ^ p) ^ (1 / p)
/-- Classical Sobolev `W^{m, ∞}((a, b); ℝ^M)` norm. -/
def sobolevNormTop (a b : ℝ) {m M : ℕ} (g : ℝ → Fin M → ℝ) (dg : Fin m → ℝ → Fin M → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (Fin.cases (MeasureTheory.vecLpNorm ⊤ a b g) fun i ↦ MeasureTheory.vecLpNorm ⊤ a b (dg i))
/-- Zero-left-boundary Sobolev `W_0^{m, p}((a, b); ℝ^M)` norm. -/
def sobolevZeroNormLp (p : ℝ≥0∞) (a b : ℝ) {M : ℕ} (dm : ℝ → Fin M → ℝ) : ℝ :=
  MeasureTheory.vecLpNorm p a b dm
/-- Zero-left-boundary Sobolev `W_0^{m, ∞}((a, b); ℝ^M)` norm. -/
def sobolevZeroNormTop (a b : ℝ) {M : ℕ} (dm : ℝ → Fin M → ℝ) : ℝ :=
  MeasureTheory.vecLpNorm ⊤ a b dm
/-- Kimeldorf--Wahba Sobolev norm with `|g_j^{(i)}(a)|^p` jet terms. -/
def kimeldorfWahbaNormLp (p : ℝ) (a b : ℝ) {m M : ℕ} (jetA : Fin m → Fin M → ℝ)
    (dm : ℝ → Fin M → ℝ) : ℝ :=
  ((∑ j : Fin M, ∑ i : Fin m, |jetA i j| ^ p) +
    MeasureTheory.vecLpNorm (ENNReal.ofReal p) a b dm ^ p) ^ (1 / p)

/-- **Leoni's interval Sobolev interpolation inequalities**. -/
theorem thm5_leoni_interp {ι : Type*} [Fintype ι] {a b ℓ : ℝ} {p q r : ℝ≥0∞} (hp : 1 ≤ p)
    (hq : 1 ≤ q) (hqr : q ≤ r) (hℓ_pos : 0 < ℓ) (hℓ_le : ℓ ≤ b - a) {g g' : ℝ → ι → ℝ}
    (hac : MeasureTheory.IsIntervalACOn a b g g')
    (hp_fin : ∀ i, eLpNorm (g' · i) p (volume.restrict (Ioo a b)) ≠ ⊤) :
    MeasureTheory.vecLpNorm r a b g ≤
      ℓ ^ (1 / r.toReal - 1 / q.toReal) * MeasureTheory.vecLpNorm q a b g +
        ℓ ^ (1 - 1 / p.toReal + 1 / r.toReal) * MeasureTheory.vecLpNorm p a b g' :=
  MeasureTheory.leoni_interval_interp hp hq hqr hℓ_pos hℓ_le hac hp_fin

/-- Uniform `L^∞`--`L^2` multiplicative Sobolev bound. -/
theorem cor1_leoni_l2_infty {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b) {g g' : ℝ → ι → ℝ}
    (hac : MeasureTheory.IsIntervalACOn a b g g')
    (hp_fin : ∀ i, eLpNorm (g' · i) 2 (volume.restrict (Ioo a b)) ≠ ⊤)
    (hsmall : MeasureTheory.vecLpNorm 2 a b g ≤ (b - a) * MeasureTheory.vecLpNorm 2 a b g') :
    MeasureTheory.vecLpNorm ⊤ a b g ≤
      2 * Real.sqrt (MeasureTheory.vecLpNorm 2 a b g * MeasureTheory.vecLpNorm 2 a b g') :=
  MeasureTheory.leoni_interval_interp_infty_l2 hab hac hp_fin hsmall

/-- Minimum-subtracted multiplicative Sobolev inequality. -/
theorem cor2_leoni_sub_min {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a < b) {p q r : ℝ≥0∞}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hqr : q ≤ r) {g g' : ℝ → ι → ℝ}
    (hac : MeasureTheory.IsIntervalACOn a b g g')
    (hp_fin : ∀ i, eLpNorm (g' · i) p (volume.restrict (Ioo a b)) ≠ ⊤) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b)
    (hmin : ∀ x ∈ Icc a b, MeasureTheory.vecFiberNorm q (g x₀) ≤
      MeasureTheory.vecFiberNorm q (g x)) :
    MeasureTheory.vecLpNorm r a b (fun t i ↦ g t i - g x₀ i) ≤
      8 * MeasureTheory.vecLpNorm q a b g ^ MeasureTheory.leoniAlpha p q r *
        MeasureTheory.vecLpNorm p a b g' ^ (1 - MeasureTheory.leoniAlpha p q r) :=
  MeasureTheory.leoni_interval_interp_sub_min hab hp hq hqr hac hp_fin hx₀ hmin

private lemma deriv1_sub_eq_integral {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a ≤ b) (u : IntervalH2 a b E) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    u.deriv1 y - u.deriv1 x = ∫ s in x..y, u.deriv2 s := by
  have hxy := (u.intervalIntegrable_deriv2 hab).mono_set
    (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy))
  rw [u.deriv1_def, u.deriv1_def, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_add_adjacent_intervals
      (u.intervalIntegrable_deriv2_of_mem_Icc hab hx) hxy, add_sub_cancel_left]

/-- `IsIntervalACOn` bridge for vector-valued `IntervalH2 a b (Vec M)`. -/
theorem isIntervalACOn_intervalH2 {a b : ℝ} {M : ℕ} (hab : a ≤ b) (u : IntervalH2 a b (Vec M)) :
    MeasureTheory.IsIntervalACOn a b (fun t j ↦ u.eval t j) (fun t j ↦ u.deriv1 t j) ∧
      MeasureTheory.IsIntervalACOn a b (fun t j ↦ u.deriv1 t j) (fun t j ↦ u.deriv2 t j) := by
  have hac1 : MeasureTheory.IsIntervalACOn a b (fun t j ↦ u.deriv1 t j)
      (fun t j ↦ u.deriv2 t j) := MeasureTheory.isIntervalACOn_iff.mpr fun j ↦ by
    let P : Vec M →L[ℝ] ℝ := EuclideanSpace.proj j
    have hint2 : IntegrableOn (fun t ↦ P (u.deriv2 t)) (Ioc a b) volume :=
      P.integrable_comp u.integrableOn_deriv2
    refine ⟨P.continuous.comp_continuousOn (u.continuousOn_deriv1 hab),
      hint2.mono_set Ioo_subset_Ioc_self, fun x hx y hy ↦ ?_⟩
    exact (congrArg P (deriv1_sub_eq_integral hab u hx hy)).trans
      (P.intervalIntegral_comp_comm ((u.intervalIntegrable_deriv2 hab).mono_set
        (uIcc_subset_uIcc (Icc_subset_uIcc hx) (Icc_subset_uIcc hy)))).symm
  refine ⟨MeasureTheory.isIntervalACOn_of_hasDerivAt
    (fun j ↦ (EuclideanSpace.proj j : Vec M →L[ℝ] ℝ).continuous.comp_continuousOn
      (u.continuousOn_eval hab)) (fun j ↦ (hac1.memLp 1 j).integrable le_rfl) fun j t ht ↦ ?_, hac1⟩
  exact (((EuclideanSpace.proj j : Vec M →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    (u.hasDerivAt_eval hab ht)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))

/-- `IsIntervalACOn` bridge for scalar `IntervalH2 a b ℝ`. -/
theorem isIntervalACOn_scalar_intervalH2 {a b : ℝ} (hab : a ≤ b) (u : IntervalH2 a b ℝ) :
    MeasureTheory.IsIntervalACOn a b (fun t (_ : Unit) ↦ u.eval t)
        (fun t (_ : Unit) ↦ u.deriv1 t) ∧
      MeasureTheory.IsIntervalACOn a b (fun t (_ : Unit) ↦ u.deriv1 t)
        (fun t (_ : Unit) ↦ u.deriv2 t) := by
  have hac1 : MeasureTheory.IsIntervalACOn a b (fun t (_ : Unit) ↦ u.deriv1 t)
      (fun t (_ : Unit) ↦ u.deriv2 t) := MeasureTheory.isIntervalACOn_iff.mpr fun _ ↦
    ⟨u.continuousOn_deriv1 hab, u.integrableOn_deriv2.mono_set Ioo_subset_Ioc_self,
      fun _ hx _ hy ↦ deriv1_sub_eq_integral hab u hx hy⟩
  exact ⟨MeasureTheory.isIntervalACOn_of_hasDerivAt (fun _ ↦ u.continuousOn_eval hab)
    (fun _ ↦ (hac1.memLp 1 ()).integrable le_rfl) (fun _ _ ht ↦ u.hasDerivAt_eval hab ht), hac1⟩

/-- `W^{2, 2} ⊆ W^{1, 1}` embedding and interpolation applicability. -/
theorem cor3_w22_interp {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b) {g g' g'' : ℝ → ι → ℝ}
    (hg_cont : ∀ i, ContinuousOn (g · i) (Icc a b))
    (hg'_cont : ∀ i, ContinuousOn (g' · i) (Icc a b))
    (hg_deriv : ∀ i, ∀ x ∈ Ioo a b, HasDerivAt (g · i) (g' x i) x)
    (hg'_deriv : ∀ i, ∀ x ∈ Ioo a b, HasDerivAt (g' · i) (g'' x i) x)
    (hg''_l2 : ∀ i, MemLp (g'' · i) 2 (volume.restrict (Ioo a b))) :
    MeasureTheory.IsIntervalACOn a b g g' ∧ MeasureTheory.IsIntervalACOn a b g' g'' ∧
      MeasureTheory.vecLpNorm 1 a b g ≤
        Real.sqrt ((Fintype.card ι : ℝ) * (b - a)) * MeasureTheory.vecLpNorm 2 a b g ∧
      MeasureTheory.vecLpNorm 1 a b g' ≤
        Real.sqrt ((Fintype.card ι : ℝ) * (b - a)) * MeasureTheory.vecLpNorm 2 a b g' := by
  obtain ⟨hac, hac'⟩ := MeasureTheory.isIntervalACOn_of_twice hg_cont hg'_cont hg_deriv hg'_deriv
    hg''_l2
  exact ⟨hac, hac', MeasureTheory.vecLpNorm_one_le_sqrt_mul_two hab (hac.eLpNorm_ne_top 2),
    MeasureTheory.vecLpNorm_one_le_sqrt_mul_two hab (hac'.eLpNorm_ne_top 2)⟩

/-- **Explicit two-sided Sobolev norm equivalence**. -/
theorem lem1_norm_equiv {a b : ℝ} (hab : a < b) (u : IntervalH2 a b ℝ) :
    u.sobolevH2Norm ^ 2 ≤
        (2 * (b - a) * max 1 (b - a) * (2 * max 1 (b - a) ^ 2 + 1) + 1) * ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ (4 / (b - a) * max 1 (b - a) ^ 2 + 1) * u.sobolevH2Norm ^ 2 :=
  ⟨u.sobolevH2Norm_sq_le hab, u.norm_sq_le_sobolevH2Norm_sq hab⟩

/-- Norm equivalence on `Ω = (-1, 1)` with constants `1 / 9` and `73`. -/
theorem cor4_norm_equiv_unit (u : IntervalH2 (-1) 1 ℝ) :
    (1 / 9 : ℝ) * ‖u‖ ^ 2 ≤ u.sobolevH2Norm ^ 2 ∧ u.sobolevH2Norm ^ 2 ≤ 73 * ‖u‖ ^ 2 :=
  ⟨u.one_ninth_norm_sq_le_sobolevH2Norm_sq, u.sobolevH2Norm_sq_le_73⟩

/-- Vector-valued Sobolev norm equivalence on `(a, b)`. -/
theorem cor5_norm_equiv_vec {a b : ℝ} {M : ℕ} (hab : a < b) (u : IntervalH2 a b (Vec M)) :
    u.sobolevH2Norm ^ 2 ≤
        (2 * (b - a) * max 1 (b - a) * (2 * max 1 (b - a) ^ 2 + 1) + 1) * ‖u‖ ^ 2 ∧
      ‖u‖ ^ 2 ≤ (4 / (b - a) * max 1 (b - a) ^ 2 + 1) * u.sobolevH2Norm ^ 2 :=
  ⟨u.sobolevH2Norm_sq_le hab, u.norm_sq_le_sobolevH2Norm_sq hab⟩

/-- **Reproducing kernel Hilbert space structure and kernel formula**. -/
theorem prop2_sobolev_rkhs {a b : ℝ} {m : ℕ} (hab : a < b) (hm : 1 ≤ m) :
    (∀ (u : IntervalHm a b m ℝ) {t : ℝ}, t ∈ Icc a b →
        ⟪u, SmoothingSpline.intervalHmFeature a b m t⟫_ℝ = u.eval t) ∧
      (∀ {t s : ℝ}, t ∈ Icc a b → (SmoothingSpline.intervalHmFeature a b m s).eval t =
        SmoothingSpline.intervalHmKernel a b m t s) ∧
      Matrix.PosSemidef (fun x y : Icc a b ↦ SmoothingSpline.intervalHmKernel a b m x.1 y.1) ∧
      (∀ (u : IntervalHm0 a b m ℝ) {t : ℝ}, t ∈ Icc a b →
        ⟪u, SmoothingSpline.intervalHm0Feature a b m t⟫_ℝ = u.eval t) ∧
      (∀ {t s : ℝ}, t ∈ Icc a b → (SmoothingSpline.intervalHm0Feature a b m s).eval t =
        SmoothingSpline.intervalHm0Kernel a b m t s) ∧
      Matrix.PosSemidef (fun x y : Icc a b ↦ SmoothingSpline.intervalHm0Kernel a b m x.1 y.1) ∧
      (∀ {t : ℝ}, t ∈ Icc a b →
        ∃! k : IntervalHm a b m ℝ, ∀ u : IntervalHm a b m ℝ, u.sobolevInner k = u.eval t) := by
  let _ : Fact (a < b) := ⟨hab⟩; let _ : Fact (1 ≤ m) := ⟨hm⟩
  refine ⟨fun u _ ht ↦ SmoothingSpline.inner_intervalHmFeature_eq_eval hm u ht,
    fun ht ↦ SmoothingSpline.intervalHmFeature_eval hm ht,
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := IntervalHm a b m ℝ)
      (SmoothingSpline.kernel_intervalHm_one a b m)).1,
    fun u _ ht ↦ SmoothingSpline.inner_intervalHm0Feature_eq_eval hm u ht,
    fun ht ↦ SmoothingSpline.intervalHm0Feature_eval hm ht,
    (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := IntervalHm0 a b m ℝ)
      (SmoothingSpline.kernel_intervalHm0_one a b m)).1,
    fun ht ↦ IntervalHm.existsUnique_sobolevInner_eq_eval hab hm ht⟩

/-- Explicit Taylor--Peano reproducing kernel formula on `(a, b)`. -/
theorem prop2_sobolev_kernel_formula (a b : ℝ) {m : ℕ} (hm : 2 ≤ m) (t s : ℝ) :
    SmoothingSpline.intervalHmKernel a b m t s =
      (∑ j : Fin m, (t - a) ^ j.1 * (s - a) ^ j.1 / ((j.1.factorial : ℝ) ^ 2)) +
        ∫ x in Ioo a b, (max (t - x) 0) ^ (m - 1) * (max (s - x) 0) ^ (m - 1) /
          (((m - 1).factorial : ℝ) ^ 2) := by
  change (∑ j : Fin m, (t - a) ^ j.1 * (s - a) ^ j.1 / ((j.1.factorial : ℝ) ^ 2)) +
      SmoothingSpline.intervalHm0Kernel a b m t s = _
  rw [SmoothingSpline.intervalHm0Kernel_eq_posPartPow a b hm t s, integral_Ioc_eq_integral_Ioo]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  have hp : ∀ z : ℝ, SmoothingSpline.posPartPow (m - 1) z =
      (max z 0) ^ (m - 1) / (((m - 1).factorial : ℝ)) := fun _ ↦ rfl
  rw [hp, hp]; ring

end Papers.arxiv_2406_00300
