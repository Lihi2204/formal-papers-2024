module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, "On split families of Thue
   equations with linear recurrence sequences as factors", arXiv:2406.01111,
   https://arxiv.org/abs/2406.01111. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01111.MainTheoremPrep
public import Papers.arxiv_2406_01111.SmallIndexFiniteness
public import PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz

/-!
# Baker–Wüstholz Bound, Theorem 1, and Corollary 2 (`main.tex:132–161`, `766–792`)

This module completes the formalization of Tobias Hilgart, *"On split families of Thue equations
with linear recurrence sequences as factors"* (`arXiv:2406.01111v1`):

1. **Theorem 10 (`baker_wustholz_thm`, `main.tex:718–729`) & Baker–Wüstholz polynomial bound
   (`log_abs_y_poly_upper`, `main.tex:789`)**:
   stating the Baker–Wüstholz lower bound (`baker_wustholz_thm`, proved via
   `Real.bakerWustholz_linearForm_log`) and applying it to the $d$-term linear form $I_n \Lambda$
   in the splitting field of $f_n(X, 1)$ to obtain $\log|y| \le C n^{2d}$ for all sufficiently large
   $n$ and $|y| \ge 2$.
2. **Unconditional fixed-index finiteness (`finite_thueSplitEval_solutions`)**:
   finiteness of solutions $(x, y) \in \mathbb{Z}^2$ for every fixed $n \in \mathbb{N}$ via
   factorization of $f_n(X, 1)$ over $\mathbb{Q}$, Siegel's identity, and
   `NumberField.Units.finite_unitEquation_solutions`.
3. **Theorem 1 (`main_theorem_large_n`, `main_theorem`, `thm:main`) & Corollary 2
   (`eventually_only_trivialSolutions`)**: comparing $\log|y| = O(n^{2d})$ against the
   doubly-exponential lower bound $\log|y| \gg n^{-(d-4)} (\gamma / \gamma_{d-3})^n$
   (`double_exp_lower_bound`, Eq. 16) to bound $\max\{\log|x|, \log|y|, n\} \le \kappa$ and
   prove that for $n \ge n_0$ only the trivial solutions exist, instantiated on
   `exampleSplitRecurrenceFamily`.
-/

public section

open Filter Module NumberField NumberField.InfinitePlace NumberField.Units
open Polynomial TauCeti TauCeti.GlobalNumberFields TauCeti.NumberField TauCeti.NumberField.Units
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111
namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)

private theorem G_isBigO (i : Fin d) :
    IsBigOSeq (fun n ↦ (F.G i n : ℝ)) (fun n ↦ F.γ i ^ n) := by
  obtain ⟨_, ⟨hγ0, _, n₀, hn₀⟩ | ⟨hγ_pos, _⟩⟩ := F.dominant i
  · refine ⟨1, zero_lt_one, n₀, fun n hn ↦ ?_⟩
    dsimp only
    rw [hn₀ n hn, Int.cast_zero, abs_zero]
    exact mul_nonneg zero_le_one (pow_nonneg (F.γ_nonneg i) n)
  · exact ((F.dominant i).abs_isBigTheta_and_one_le hγ_pos).1.1

/-! ### Baker–Wüstholz Lower Bound and Polynomial Upper Bound on $\log|y|$ (`main.tex:766–790`) -/

private lemma log_bakerCoeffBound_upper {m : ℕ} (bVec : Fin m → ℤ) {C n y : ℝ}
    (hC : 0 < C) (hn : 2 ≤ n) (hy : 1 / 2 ≤ Real.log y) {d : ℕ} (hd : 4 ≤ d)
    (hb : ∀ i : Fin m, |(bVec i : ℝ)| ≤ (3 * C + 4) * n ^ (d - 2) * Real.log y) :
    Real.log (NumberField.bakerCoeffBound bVec) ≤
      (Real.log (3 * C + 4) + 2 * (d : ℝ) + 2) * (n + Real.log (Real.log y)) := by
  have hn_pos : 0 < n := by linarith
  have hy_pos : 0 < Real.log y := by linarith
  rw [NumberField.bakerCoeffBound_def]
  have hmax_le : max (Real.exp 1)
      ((Finset.univ.sup fun i : Fin m ↦ (bVec i).natAbs : ℕ) : ℝ) ≤
      (3 * C + 4) * n ^ (d - 2) * Real.log y := by
    refine max_le ?_ ?_
    · have hexp1 : Real.exp 1 ≤ 4 := by
        have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hneg := Real.add_one_le_exp (-(1 / 2 : ℝ))
          rw [Real.exp_neg] at hneg
          rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hneg
          linarith
        rw [show (1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hd2 : 2 ≤ d - 2 := by omega
      have hnp : (4 : ℝ) ≤ n ^ (d - 2) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ n ^ 2 := pow_le_pow_left₀ (by norm_num) hn 2
          _ ≤ n ^ (d - 2) := pow_le_pow_right₀ (by linarith) hd2
      have h1 : 4 * 4 * (1 / 2 : ℝ) ≤ (3 * C + 4) * n ^ (d - 2) * Real.log y := by
        gcongr; linarith
      linarith
    · have hsup_le : (Finset.univ.sup fun i : Fin m ↦ (bVec i).natAbs) ≤
          Nat.floor ((3 * C + 4) * n ^ (d - 2) * Real.log y) := by
        rw [Finset.sup_le_iff]
        intro i _
        rw [Nat.le_floor_iff (by positivity)]
        have hm := hb i
        rwa [← Int.cast_abs, ← Int.natCast_natAbs] at hm
      exact (Nat.cast_le.mpr hsup_le).trans (Nat.floor_le (by positivity))
  have hlog1 := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _)) hmax_le
  rw [Real.log_mul (by positivity) hy_pos.ne',
    Real.log_mul (by positivity) (pow_pos hn_pos (d - 2)).ne', Real.log_pow] at hlog1
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlogn_le_n : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos hn_pos; linarith
  have hd2_le : ((d - 2 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show d - 2 ≤ d by omega)
  have hlog_logy_ge : -1 ≤ Real.log (Real.log y) := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log y) :=
      Real.log_le_log (by norm_num) hy
    have h2 : -1 ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv, neg_le_neg_iff]
      have := Real.log_le_sub_one_of_pos zero_lt_two; linarith
    exact h2.trans h1
  have hsum_pos : 1 ≤ n + Real.log (Real.log y) := by linarith
  have hn_le_2sum : n ≤ 2 * (n + Real.log (Real.log y)) := by linarith
  have hlogC_pos : 0 < Real.log (3 * C + 4) := Real.log_pos (by linarith)
  calc Real.log (max (Real.exp 1) _)
      ≤ Real.log (3 * C + 4) + ((d - 2 : ℕ) : ℝ) * Real.log n +
          Real.log (Real.log y) := hlog1
    _ ≤ Real.log (3 * C + 4) + (d : ℝ) * n + (n + Real.log (Real.log y)) := by
        gcongr
        linarith
    _ ≤ Real.log (3 * C + 4) * (n + Real.log (Real.log y)) +
          (2 * (d : ℝ)) * (n + Real.log (Real.log y)) +
          2 * (n + Real.log (Real.log y)) := by
        nlinarith
    _ = (Real.log (3 * C + 4) + 2 * (d : ℝ) + 2) * (n + Real.log (Real.log y)) := by
        ring

private lemma gamma_le_topRoot {d : ℕ} (F : SplitRecurrenceFamily d) (i : Fin d) :
    F.γ i ≤ F.topRoot := by
  have hd := F.hd
  rcases eq_or_ne i.1 (d - 1) with hid | hid
  · have hieq : i = ⟨d - 1, by omega⟩ := Fin.ext hid; rw [hieq]; exact le_rfl
  · rcases eq_or_ne i.1 (d - 2) with hip | hip
    · have hieq : i = ⟨d - 2, by omega⟩ := Fin.ext hip
      rw [hieq, F.γ_penult_eq_last]
      exact le_rfl
    · exact (F.γ_lt_of_lt_of_lt_sub_two (i := i) (j := ⟨d - 1, by omega⟩)
        (Fin.lt_def.mpr (show i.1 < d - 1 by omega)) (by omega)).le

private lemma log_abs_approxRoot_sub_le {d : ℕ} (F : SplitRecurrenceFamily d)
    {CG : ℝ} (hCG_ge1 : 1 ≤ CG) (hCG_pos : 0 < CG)
    {cG : Fin d → ℝ} (hcG : ∀ i : Fin d, cG i ≤ CG)
    {nG : Fin d → ℕ} (hnG : ∀ i : Fin d, ∀ n ≥ nG i, |(F.G i n : ℝ)| ≤ cG i * F.γ i ^ n)
    {n : ℕ} (hn_rt : F.rootThreshold ≤ n) (hn_G : ∀ i : Fin d, nG i ≤ n) (hn_1 : 1 ≤ n)
    {p q : Fin d} (hpq : p ≠ q) :
    |Real.log (|F.approxRoot n p - F.approxRoot n q|)| ≤
      (Real.log (2 * CG + 2) + Real.log F.topRoot) * (n : ℝ) := by
  have hγ_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans hγ_gt1
  have hlogγ_pos : 0 < Real.log F.topRoot := Real.log_pos hγ_gt1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1
  have hhi : |F.approxRoot n p - F.approxRoot n q| ≤ (2 * CG + 2) * F.topRoot ^ n := by
    have hp_G := F.abs_approxRoot_sub_G_le hn_rt p
    have hq_G := F.abs_approxRoot_sub_G_le hn_rt q
    have hp_O := hnG p n (hn_G p)
    have hq_O := hnG q n (hn_G q)
    have hGp_le : |(F.G p n : ℝ)| ≤ CG * F.topRoot ^ n :=
      hp_O.trans (mul_le_mul (hcG p) (pow_le_pow_left₀ (F.γ_nonneg p) (gamma_le_topRoot F p) n)
        (pow_nonneg (F.γ_nonneg p) n) hCG_pos.le)
    have hGq_le : |(F.G q n : ℝ)| ≤ CG * F.topRoot ^ n :=
      hq_O.trans (mul_le_mul (hcG q) (pow_le_pow_left₀ (F.γ_nonneg q) (gamma_le_topRoot F q) n)
        (pow_nonneg (F.γ_nonneg q) n) hCG_pos.le)
    have hpow1 : (1 : ℝ) ≤ F.topRoot ^ n := one_le_pow₀ hγ_gt1.le
    have htri1 := abs_sub (F.approxRoot n p) (F.approxRoot n q)
    have htri2 : |F.approxRoot n p| ≤ |F.approxRoot n p - (F.G p n : ℝ)| + |(F.G p n : ℝ)| := by
      simpa using abs_add_le (F.approxRoot n p - (F.G p n : ℝ)) (F.G p n : ℝ)
    have htri3 : |F.approxRoot n q| ≤ |F.approxRoot n q - (F.G q n : ℝ)| + |(F.G q n : ℝ)| := by
      simpa using abs_add_le (F.approxRoot n q - (F.G q n : ℝ)) (F.G q n : ℝ)
    linarith
  have hlo : (1 / 2 : ℝ) ≤ |F.approxRoot n p - F.approxRoot n q| := by
    have hG_ne : F.G p n ≠ F.G q n := fun h ↦ hpq ((F.rootThreshold_spec hn_rt).1 h)
    have hG1 : (1 : ℝ) ≤ |(F.G p n : ℝ) - (F.G q n : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hG_ne)
    have hp_G := F.abs_approxRoot_sub_G_le hn_rt p
    have hq_G := F.abs_approxRoot_sub_G_le hn_rt q
    have heq : F.approxRoot n p - F.approxRoot n q =
        ((F.G p n : ℝ) - (F.G q n : ℝ)) +
          ((F.approxRoot n p - (F.G p n : ℝ)) - (F.approxRoot n q - (F.G q n : ℝ))) := by ring
    rw [heq]
    have htri := abs_sub_abs_le_abs_sub ((F.G p n : ℝ) - (F.G q n : ℝ))
      (-((F.approxRoot n p - (F.G p n : ℝ)) - (F.approxRoot n q - (F.G q n : ℝ))))
    rw [sub_neg_eq_add, abs_neg] at htri
    have hrem := abs_sub (F.approxRoot n p - (F.G p n : ℝ)) (F.approxRoot n q - (F.G q n : ℝ))
    linarith
  have habs_pos : 0 < |F.approxRoot n p - F.approxRoot n q| := by linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log |F.approxRoot n p - F.approxRoot n q| :=
      Real.log_le_log (by norm_num) hlo
    have h2 : -1 ≤ Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv, neg_le_neg_iff]
      have := Real.log_le_sub_one_of_pos zero_lt_two; linarith
    have hpos_rhs : 1 ≤ (Real.log (2 * CG + 2) + Real.log F.topRoot) * (n : ℝ) := by
      have hlog_ge : 1 ≤ Real.log (2 * CG + 2) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        have hexp1 : Real.exp 1 ≤ 4 := by
          have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hneg := Real.add_one_le_exp (-(1 / 2 : ℝ))
            rw [Real.exp_neg] at hneg
            rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at hneg
            linarith
          rw [show (1 : ℝ) = (1 / 2 : ℝ) + (1 / 2 : ℝ) by norm_num, Real.exp_add]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        linarith only [hexp1, hCG_ge1]
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (Real.log (2 * CG + 2) + Real.log F.topRoot) * (n : ℝ) :=
            mul_le_mul (by linarith only [hlog_ge, hlogγ_pos]) hn_ge1 zero_le_one (by positivity)
    linarith
  · have h1 := Real.log_le_log habs_pos hhi
    rw [Real.log_mul (by positivity) (pow_pos hγ_pos n).ne', Real.log_pow] at h1
    have hlog_pos2 : 0 < Real.log (2 * CG + 2) := Real.log_pos (by linarith)
    calc Real.log |F.approxRoot n p - F.approxRoot n q|
        ≤ Real.log (2 * CG + 2) + (n : ℝ) * Real.log F.topRoot := h1
      _ = 1 * Real.log (2 * CG + 2) + (n : ℝ) * Real.log F.topRoot := by ring
      _ ≤ (n : ℝ) * Real.log (2 * CG + 2) + (n : ℝ) * Real.log F.topRoot := by gcongr
      _ = (Real.log (2 * CG + 2) + Real.log F.topRoot) * (n : ℝ) := by ring

private lemma bakerModifiedHeight_gammaVec_le {d : ℕ} (F : SplitRecurrenceFamily d)
    {L : Type*} [Field L] [CharZero L] [NumberField L] (σL : L →+* ℝ) (αL : Fin d → L)
    {n : ℕ} (hn_rt : F.rootThreshold ≤ n) (hn_1 : 1 ≤ n)
    (hαL_root : ∀ i : Fin d, Polynomial.aeval (αL i) (F.polyQ n) = 0)
    (hαL_emb : ∀ i : Fin d, σL (αL i) = F.approxRoot n i)
    {Ch CG BEnt : ℝ} (hCh : 0 < Ch) (hCG_ge1 : 1 ≤ CG) (hCG_pos : 0 < CG) (hBEnt_pos : 0 < BEnt)
    (hα_ht : ∀ i : Fin d, absLogHeight₁ (αL i) ≤ Ch * (n : ℝ))
    {cG : Fin d → ℝ} (hcG : ∀ i : Fin d, cG i ≤ CG)
    {nG : Fin d → ℕ} (hnG : ∀ i : Fin d, ∀ m ≥ nG i, |(F.G i m : ℝ)| ≤ cG i * F.γ i ^ m)
    (hn_G : ∀ i : Fin d, nG i ≤ n)
    {cEnt : Fin d × Fin d → ℝ} (hcEnt : ∀ p : Fin d × Fin d, cEnt p ≤ BEnt)
    {nEnt : Fin d × Fin d → ℕ}
    (hnEnt : ∀ p : Fin d × Fin d, ∀ m ≥ nEnt p, |Real.log (|F.eta m p.1 p.2|)| ≤ cEnt p * (m : ℝ))
    (hn_Ent : ∀ p : Fin d × Fin d, nEnt p ≤ n)
    {j k l : Fin d} (hjk : j ≠ k) (hjl : j ≠ l)
    (γVec : Fin ((d - 1) + 1) → L)
    (hγVec0 : γVec 0 =
      (if 0 ≤ (F.approxRoot n j - F.approxRoot n k) / (F.approxRoot n j - F.approxRoot n l)
        then (1 : L) else -1) * ((αL j - αL k) / (αL j - αL l)))
    (hγVecSucc : ∀ c : Fin (d - 1), γVec c.succ =
      (if 0 ≤ F.eta n l ⟨c.1, by omega⟩ / F.eta n k ⟨c.1, by omega⟩
        then (1 : L) else -1) *
        ((αL l - (F.G ⟨c.1, by omega⟩ n : L)) / (αL k - (F.G ⟨c.1, by omega⟩ n : L))))
    (hγVec_pos : ∀ m : Fin ((d - 1) + 1), 0 < σL (γVec m)) (m : Fin ((d - 1) + 1)) :
    NumberField.bakerModifiedHeight (Complex.ofRealHom.comp σL) (γVec m) ≤
      (4 * Ch + 4 * (Real.log CG + Real.log F.topRoot) + 2 * BEnt + 4) * (n : ℝ) := by
  have hd := F.hd
  have hγ_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans hγ_gt1
  have hlogγ_pos : 0 < Real.log F.topRoot := Real.log_pos hγ_gt1
  have hlogCG_nn : 0 ≤ Real.log CG := Real.log_nonneg hCG_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_1
  have hfin_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := by
    exact_mod_cast (Module.finrank_pos : 1 ≤ Module.finrank ℚ L)
  have hα_inj : Function.Injective (F.approxRoot n) := by
    intro p q hpq
    by_contra hpq'
    have hG_ne : F.G p n ≠ F.G q n := fun h ↦ hpq' ((F.rootThreshold_spec hn_rt).1 h)
    have hG1 : (1 : ℝ) ≤ |(F.G p n : ℝ) - (F.G q n : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hG_ne)
    have hp_G := F.abs_approxRoot_sub_G_le hn_rt p
    have hq_G := F.abs_approxRoot_sub_G_le hn_rt q
    have htri := abs_sub ((F.G p n : ℝ) - F.approxRoot n p) ((F.G q n : ℝ) - F.approxRoot n q)
    rw [hpq, sub_sub_sub_cancel_right] at htri
    rw [abs_sub_comm] at hp_G
    rw [abs_sub_comm] at hq_G
    rw [hpq] at hp_G
    linarith
  have hG_ht : ∀ i : Fin d, absLogHeight₁ (F.G i n : L) ≤
      (Real.log CG + Real.log F.topRoot) * (n : ℝ) := by
    intro i
    have hcast : (F.G i n : L) = ((F.G i n : ℚ) : L) := by simp
    rw [hcast, NumberField.absLogHeight₁_ratCast, Rat.logHeight₁_eq_log_max]
    simp only [Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_one]
    have h1 := hnG i n (hn_G i)
    have hmax_le : max ((F.G i n).natAbs : ℝ) 1 ≤ CG * F.topRoot ^ n := by
      have hnat : ((F.G i n).natAbs : ℝ) = |(F.G i n : ℝ)| := by simp [Int.cast_abs]
      rw [hnat]
      refine max_le ?_ ?_
      · exact h1.trans (mul_le_mul (hcG i)
          (pow_le_pow_left₀ (F.γ_nonneg i) (gamma_le_topRoot F i) n)
          (pow_nonneg (F.γ_nonneg i) n) hCG_pos.le)
      · calc (1 : ℝ) ≤ CG * 1 := by linarith only [hCG_ge1]
          _ ≤ CG * F.topRoot ^ n :=
              mul_le_mul_of_nonneg_left (one_le_pow₀ hγ_gt1.le) hCG_pos.le
    have hlog := Real.log_le_log (by positivity) hmax_le
    rw [Real.log_mul hCG_pos.ne' (pow_pos hγ_pos n).ne', Real.log_pow] at hlog
    calc Real.log (max ((F.G i n).natAbs : ℝ) 1)
        ≤ Real.log CG + (n : ℝ) * Real.log F.topRoot := hlog
      _ ≤ (n : ℝ) * Real.log CG + (n : ℝ) * Real.log F.topRoot := by
          gcongr
          exact le_mul_of_one_le_left hlogCG_nn hn_ge1
      _ = (Real.log CG + Real.log F.topRoot) * (n : ℝ) := by ring
  rw [NumberField.bakerModifiedHeight_def]
  have hnorm_eq : ‖Complex.log ((Complex.ofRealHom.comp σL) (γVec m))‖ =
      |Real.log (σL (γVec m))| := by
    simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe,
      ← Complex.ofReal_log (hγVec_pos m).le, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  have h1d : 1 / (Module.finrank ℚ L : ℝ) ≤
      (4 * Ch + 4 * (Real.log CG + Real.log F.topRoot) + 2 * BEnt + 4) * (n : ℝ) := by
    have hC1 : (1 : ℝ) ≤ 4 * Ch + 4 * (Real.log CG + Real.log F.topRoot) + 2 * BEnt + 4 := by
      linarith only [hCh, hlogCG_nn, hlogγ_pos, hBEnt_pos]
    calc 1 / (Module.finrank ℚ L : ℝ) ≤ 1 := div_le_one_of_le₀ hfin_ge1 (by positivity)
      _ = 1 * 1 := (one_mul 1).symm
      _ ≤ (4 * Ch + 4 * (Real.log CG + Real.log F.topRoot) + 2 * BEnt + 4) * (n : ℝ) :=
          mul_le_mul hC1 hn_ge1 zero_le_one (by linarith only [hC1])
  have hlog_div : |Real.log (σL (γVec m))| / (Module.finrank ℚ L : ℝ) ≤ |Real.log (σL (γVec m))| :=
    div_le_self (abs_nonneg _) hfin_ge1
  refine max_le ?_ (max_le (hlog_div.trans ?_) h1d)
  · refine Fin.cases ?_ ?_ m
    · rw [hγVec0]
      set r0 : ℝ := (F.approxRoot n j - F.approxRoot n k) / (F.approxRoot n j - F.approxRoot n l)
      have hs0_ht : absLogHeight₁ (if 0 ≤ r0 then (1 : L) else -1) = 0 := by
        split_ifs <;> simp [NumberField.absLogHeight₁_one]
      have halg : ∀ i : Fin d, IsAlgebraic ℚ (αL i) := fun i ↦
        IsIntegral.isAlgebraic ⟨F.polyQ n,
          (thueSplitUnivar_monic (by omega) F.G n).map (Int.castRingHom ℚ), hαL_root i⟩
      have hnum_alg : IsAlgebraic ℚ (αL j - αL k) := (halg j).sub (halg k)
      have hden_alg : IsAlgebraic ℚ (αL j - αL l)⁻¹ := ((halg j).sub (halg l)).inv
      have hs_alg : IsAlgebraic ℚ (if 0 ≤ r0 then (1 : L) else -1) := by
        split_ifs
        · exact isIntegral_one.isAlgebraic
        · exact isIntegral_one.neg.isAlgebraic
      rw [div_eq_mul_inv]
      calc absLogHeight₁ ((if 0 ≤ r0 then (1 : L) else -1) * ((αL j - αL k) * (αL j - αL l)⁻¹))
          ≤ absLogHeight₁ (if 0 ≤ r0 then (1 : L) else -1) +
              absLogHeight₁ ((αL j - αL k) * (αL j - αL l)⁻¹) :=
            NumberField.absLogHeight₁_mul_le hs_alg (hnum_alg.mul hden_alg)
        _ ≤ 0 + (absLogHeight₁ (αL j - αL k) + absLogHeight₁ (αL j - αL l)⁻¹) := by
            rw [hs0_ht]; gcongr; exact NumberField.absLogHeight₁_mul_le hnum_alg hden_alg
        _ ≤ (Real.log 2 + absLogHeight₁ (αL j) + absLogHeight₁ (αL k)) +
              (Real.log 2 + absLogHeight₁ (αL j) + absLogHeight₁ (αL l)) := by
            rw [zero_add, NumberField.absLogHeight₁_inv]
            exact add_le_add
              (NumberField.absLogHeight₁_sub_le (halg j) (halg k))
              (NumberField.absLogHeight₁_sub_le (halg j) (halg l))
        _ ≤ ((n : ℝ) + Ch * (n : ℝ) + Ch * (n : ℝ)) +
              ((n : ℝ) + Ch * (n : ℝ) + Ch * (n : ℝ)) := by
            have hlog2_le : Real.log 2 ≤ (n : ℝ) := by
              have := Real.log_le_sub_one_of_pos zero_lt_two; linarith
            have := hα_ht j; have := hα_ht k; have := hα_ht l
            linarith
        _ ≤ (4 * Ch + 4 * (Real.log CG + Real.log F.topRoot) + 2 * BEnt + 4) * (n : ℝ) := by
            have hC : 4 * Ch + 2 ≤
                4 * Ch + 4 * (Real.log CG + Real.log F.topRoot) + 2 * BEnt + 4 := by
              linarith only [hlogCG_nn, hlogγ_pos, hBEnt_pos]
            have hsum : ((n : ℝ) + Ch * (n : ℝ) + Ch * (n : ℝ)) +
                ((n : ℝ) + Ch * (n : ℝ) + Ch * (n : ℝ)) = (4 * Ch + 2) * (n : ℝ) := by ring
            rw [hsum]
            exact mul_le_mul_of_nonneg_right hC hn_pos.le
    · intro c
      rw [hγVecSucc c]
      let ic : Fin d := ⟨c.1, by omega⟩
      have hs_ht : absLogHeight₁ (if 0 ≤ F.eta n l ic / F.eta n k ic then (1 : L) else -1) = 0 := by
        split_ifs <;> simp [NumberField.absLogHeight₁_one]
      have halg : ∀ i : Fin d, IsAlgebraic ℚ (αL i) := fun i ↦
        IsIntegral.isAlgebraic ⟨F.polyQ n,
          (thueSplitUnivar_monic (by omega) F.G n).map (Int.castRingHom ℚ), hαL_root i⟩
      have hG_alg : IsAlgebraic ℚ (F.G ic n : L) :=
        (isIntegral_intCast (F.G ic n)).isAlgebraic
      have hnum_alg : IsAlgebraic ℚ (αL l - (F.G ic n : L)) := (halg l).sub hG_alg
      have hden_alg : IsAlgebraic ℚ (αL k - (F.G ic n : L))⁻¹ := ((halg k).sub hG_alg).inv
      have hs_alg : IsAlgebraic ℚ (if 0 ≤ F.eta n l ic / F.eta n k ic then (1 : L) else -1) := by
        split_ifs
        · exact isIntegral_one.isAlgebraic
        · exact isIntegral_one.neg.isAlgebraic
      calc absLogHeight₁ ((if 0 ≤ F.eta n l ic / F.eta n k ic then (1 : L) else -1) *
            ((αL l - (F.G ic n : L)) / (αL k - (F.G ic n : L))))
          = absLogHeight₁ ((if 0 ≤ F.eta n l ic / F.eta n k ic then (1 : L) else -1) *
              ((αL l - (F.G ic n : L)) * (αL k - (F.G ic n : L))⁻¹)) := by
              rw [div_eq_mul_inv (αL l - (F.G ic n : L))]
        _ ≤ absLogHeight₁ (if 0 ≤ F.eta n l ic / F.eta n k ic then (1 : L) else -1) +
              absLogHeight₁ ((αL l - (F.G ic n : L)) * (αL k - (F.G ic n : L))⁻¹) :=
            NumberField.absLogHeight₁_mul_le hs_alg (hnum_alg.mul hden_alg)
        _ ≤ 0 + (absLogHeight₁ (αL l - (F.G ic n : L)) +
              absLogHeight₁ (αL k - (F.G ic n : L))⁻¹) := by
            rw [hs_ht]; gcongr; exact NumberField.absLogHeight₁_mul_le hnum_alg hden_alg
        _ ≤ (Real.log 2 + absLogHeight₁ (αL l) + absLogHeight₁ (F.G ic n : L)) +
              (Real.log 2 + absLogHeight₁ (αL k) + absLogHeight₁ (F.G ic n : L)) := by
            rw [zero_add, NumberField.absLogHeight₁_inv]
            exact add_le_add
              (NumberField.absLogHeight₁_sub_le (halg l) hG_alg)
              (NumberField.absLogHeight₁_sub_le (halg k) hG_alg)
        _ ≤ ((n : ℝ) + Ch * (n : ℝ) + (Real.log CG + Real.log F.topRoot) * (n : ℝ)) +
              ((n : ℝ) + Ch * (n : ℝ) + (Real.log CG + Real.log F.topRoot) * (n : ℝ)) := by
            have hlog2_le : Real.log 2 ≤ (n : ℝ) := by
              have := Real.log_le_sub_one_of_pos zero_lt_two; linarith
            have := hα_ht l; have := hα_ht k; have := hG_ht ic
            linarith
        _ ≤ (4 * Ch + 4 * (Real.log CG + Real.log F.topRoot) + 2 * BEnt + 4) * (n : ℝ) := by
            have hC : 2 * Ch + 2 * (Real.log CG + Real.log F.topRoot) + 2 ≤
                4 * Ch + 4 * (Real.log CG + Real.log F.topRoot) + 2 * BEnt + 4 := by
              linarith only [hCh, hlogCG_nn, hlogγ_pos, hBEnt_pos]
            have hsum : ((n : ℝ) + Ch * (n : ℝ) + (Real.log CG + Real.log F.topRoot) * (n : ℝ)) +
                ((n : ℝ) + Ch * (n : ℝ) + (Real.log CG + Real.log F.topRoot) * (n : ℝ)) =
                (2 * Ch + 2 * (Real.log CG + Real.log F.topRoot) + 2) * (n : ℝ) := by ring
            rw [hsum]
            exact mul_le_mul_of_nonneg_right hC hn_pos.le
  · refine Fin.cases ?_ ?_ m
    · rw [hγVec0, map_mul, map_div₀, map_sub, map_sub, hαL_emb, hαL_emb, hαL_emb]
      have hs0 : σL (if 0 ≤ (F.approxRoot n j - F.approxRoot n k) /
          (F.approxRoot n j - F.approxRoot n l) then (1 : L) else -1) *
          ((F.approxRoot n j - F.approxRoot n k) / (F.approxRoot n j - F.approxRoot n l)) =
          |(F.approxRoot n j - F.approxRoot n k) / (F.approxRoot n j - F.approxRoot n l)| := by
        split_ifs with h0
        · simp [abs_of_nonneg h0]
        · push Not at h0; simp [abs_of_neg h0]
      rw [hs0, abs_div, Real.log_div
        (abs_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hjk (hα_inj h)))
        (abs_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hjl (hα_inj h)))]
      have h1 := log_abs_approxRoot_sub_le F hCG_ge1 hCG_pos hcG hnG hn_rt hn_G hn_1 hjk
      have h2 := log_abs_approxRoot_sub_le F hCG_ge1 hCG_pos hcG hnG hn_rt hn_G hn_1 hjl
      have htri := abs_sub (Real.log |F.approxRoot n j - F.approxRoot n k|)
        (Real.log |F.approxRoot n j - F.approxRoot n l|)
      have hlog_mono : Real.log (2 * CG + 2) ≤ Real.log CG + 2 := by
        have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
          have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith
        have hle : 2 * CG + 2 ≤ CG * Real.exp 2 := by
          have hm := mul_le_mul_of_nonneg_left hexp2 hCG_pos.le
          linarith only [hm, hCG_ge1]
        calc Real.log (2 * CG + 2) ≤ Real.log (CG * Real.exp 2) :=
              Real.log_le_log (by positivity) hle
          _ = Real.log CG + 2 := by
              rw [Real.log_mul hCG_pos.ne' (Real.exp_pos 2).ne', Real.log_exp]
      have hC : 2 * (Real.log (2 * CG + 2) + Real.log F.topRoot) ≤
          4 * Ch + 4 * (Real.log CG + Real.log F.topRoot) + 2 * BEnt + 4 := by
        rw [mul_add, mul_add]
        linarith
      have hsum : abs (Real.log |F.approxRoot n j - F.approxRoot n k| -
            Real.log |F.approxRoot n j - F.approxRoot n l|) ≤
          (2 * (Real.log (2 * CG + 2) + Real.log F.topRoot)) * (n : ℝ) := by
        linarith only [htri, h1, h2]
      exact hsum.trans (mul_le_mul_of_nonneg_right hC hn_pos.le)
    · intro c
      simp only [hγVecSucc c, map_mul, apply_ite σL, map_one, map_neg, map_div₀, map_sub,
        map_intCast, hαL_emb]
      let ic : Fin d := ⟨c.1, by omega⟩
      have hsc : (if 0 ≤ F.eta n l ic / F.eta n k ic then (1 : ℝ) else -1) *
          ((F.approxRoot n l - (F.G ic n : ℝ)) / (F.approxRoot n k - (F.G ic n : ℝ))) =
          |F.eta n l ic / F.eta n k ic| := by
        change (if 0 ≤ F.eta n l ic / F.eta n k ic then (1 : ℝ) else -1) *
          (F.eta n l ic / F.eta n k ic) = |F.eta n l ic / F.eta n k ic|
        split_ifs with hc
        · rw [one_mul, abs_of_nonneg hc]
        · rw [neg_one_mul, abs_of_neg (not_le.mp hc)]
      rw [hsc, abs_div, Real.log_div
        (abs_ne_zero.mpr (F.eta_ne_zero hn_rt l ic))
        (abs_ne_zero.mpr (F.eta_ne_zero hn_rt k ic))]
      have h1 := hnEnt (l, ic) n (hn_Ent (l, ic))
      have h2 := hnEnt (k, ic) n (hn_Ent (k, ic))
      have htri := abs_sub (Real.log |F.eta n l ic|) (Real.log |F.eta n k ic|)
      have hC : cEnt (l, ic) + cEnt (k, ic) ≤
          4 * Ch + 4 * (Real.log CG + Real.log F.topRoot) + 2 * BEnt + 4 := by
        have hc1 := hcEnt (l, ic); have hc2 := hcEnt (k, ic)
        linarith only [hCh, hlogCG_nn, hlogγ_pos, hBEnt_pos, hc1, hc2]
      have hsum : abs (Real.log |F.eta n l ic| - Real.log |F.eta n k ic|) ≤
          (cEnt (l, ic) + cEnt (k, ic)) * (n : ℝ) := by
        linarith only [htri, h1, h2]
      exact hsum.trans (mul_le_mul_of_nonneg_right hC hn_pos.le)

/-- **Section 3.2 polynomial bound (`main.tex:789`)**: combining `linearForm_upper_bound`
with `Real.bakerWustholz_linearForm_log` in the splitting field of `F.polyQ n` yields
$\log|y| \le C n^{2d}$ for all sufficiently large $n$ and every solution $(x, y)$ with
$|y| \ge 2$. -/
theorem log_abs_y_poly_upper :
    ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {x y : ℤ},
      |thueSplitEval d F.G n x y| = 1 → 2 ≤ |y| →
      Real.log |(y : ℝ)| ≤ C * (n : ℝ) ^ (2 * d) := by
  have hd := F.hd
  obtain ⟨nLin, hnLin⟩ := F.linearForm_upper_bound
  obtain ⟨cR₁, _, cI, nReg, hcR₁, _, hcI, hnReg⟩ := F.lem_regNindex
  obtain ⟨Cb, hCb, nb, hnb⟩ := F.unit_exponent_div_index_upper
  obtain ⟨Ch, hCh, nh, hnh⟩ := F.absLogHeight₁_root_polyQ_isBigO
  choose cG hcG nG hnG using fun i : Fin d ↦ G_isBigO F i
  choose cEnt hcEnt nEnt hnEnt using fun p : Fin d × Fin d ↦ F.log_abs_eta_isBigO p.1 p.2
  have hfin_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let CG : ℝ := 1 + Finset.univ.sup' hfin_d cG
  have hCG_ge1 : 1 ≤ CG := by
    obtain ⟨i, hi⟩ := hfin_d; have := hcG i; have := Finset.le_sup' cG hi; dsimp [CG]; linarith
  have hCG_pos : 0 < CG := by linarith only [hCG_ge1]
  have hfin_dd : (Finset.univ : Finset (Fin d × Fin d)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  let BEnt : ℝ := 1 + Finset.univ.sup' hfin_dd cEnt
  have hBEnt_pos : 0 < BEnt := by
    obtain ⟨p, hp⟩ := hfin_dd
    have := hcEnt p; have := Finset.le_sup' cEnt hp; dsimp [BEnt]; linarith
  have hγ_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans hγ_gt1
  have hlogγ_pos : 0 < Real.log F.topRoot := Real.log_pos hγ_gt1
  have hγsq_gt1 : 1 < F.topRoot ^ 2 := by nlinarith
  obtain ⟨nPow, hnPow⟩ := exists_const_mul_pow_le_pow (d - 2) hcI hγsq_gt1
  have hlogCG_nn : 0 ≤ Real.log CG := Real.log_nonneg (by
    obtain ⟨i, hi⟩ := hfin_d; have := hcG i; have := Finset.le_sup' cG hi; dsimp [CG]; linarith)
  let Cmod : ℝ := 4 * Ch + 4 * (Real.log CG + Real.log F.topRoot) + 2 * BEnt + 4
  have hCmod_pos : 0 < Cmod := by positivity
  let Ccoeff : ℝ := (Cb + 1) * cI + 2
  have hCcoeff_pos : 0 < Ccoeff := by positivity
  have hlogCb_pos : 0 < Real.log (3 * Ccoeff + 4) := Real.log_pos (by linarith)
  let CBW : ℝ := NumberField.bakerWustholzConst d d.factorial * Cmod ^ d *
    (Real.log (3 * Ccoeff + 4) + 2 * (d : ℝ) + 2)
  have hCBW_pos : 0 < CBW := by
    have h1 := NumberField.bakerWustholzConst_pos (show 1 ≤ d by omega) (Nat.factorial_pos d)
    positivity
  let Nall : ℕ := max (max (max F.rootThreshold nLin) (max nReg nb))
    (max (max nh (max (Finset.univ.sup nG) (Finset.univ.sup nEnt))) (max nPow 2))
  refine ⟨max (16 * CBW ^ 2) (2 * CBW), by positivity, Nall, fun n hn x y hsol hy2 ↦ ?_⟩
  have hL := le_of_max_le_left hn
  have hR := le_of_max_le_right hn
  have hn_rt : F.rootThreshold ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
  have hn_Lin : nLin ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
  have hn_Reg : nReg ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hn_b : nb ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
  have hn_h : nh ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hR)
  have hn_G : Finset.univ.sup nG ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR))
  have hn_Ent : Finset.univ.sup nEnt ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hR))
  have hn_Pow : nPow ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hR)
  have hn_2 : 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hR)
  have hn_1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_2
  have hy_ge2 : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy2
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := by linarith
  have hlogy_ge : 1 / 2 ≤ Real.log |(y : ℝ)| := by
    have h1 : Real.log 2 ≤ Real.log |(y : ℝ)| := Real.log_le_log zero_lt_two hy_ge2
    have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      rw [Real.le_log_iff_exp_le zero_lt_two]
      have hexp_neg := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at hexp_neg
      have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [le_inv_comm₀ (by norm_num) hexp_pos] at hexp_neg
      linarith
    linarith
  have hlogy_pos : 0 < Real.log |(y : ℝ)| := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by linarith : (1 : ℝ) < (n : ℝ))
  -- Step 1: Extract solution type `j`, linear form `Λ`, and unit exponents `b`
  obtain ⟨j, hj⟩ := F.exists_solutionType n x y
  have hΛ_bnd := hnLin n hn_Lin hsol hy2 hj
  dsimp only at hΛ_bnd
  set k : Fin d := if j.1 < d - 2 then ⟨d - 1, by omega⟩ else ⟨0, by omega⟩
  set l : Fin d := if j.1 < d - 2 then ⟨d - 2, by omega⟩ else ⟨1, by omega⟩
  let r0 : ℝ := (F.approxRoot n j - F.approxRoot n k) / (F.approxRoot n j - F.approxRoot n l)
  let Λ : ℝ := Real.log |F.betaConj n x y l / F.betaConj n x y k| + Real.log |r0|
  obtain ⟨hΛ_pos, hΛ_le⟩ := hΛ_bnd
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn_rt⟩
  have hfinK := (F.finrank_and_isTotallyReal_fieldK hn_rt).1
  have htotK := (F.finrank_and_isTotallyReal_fieldK hn_rt).2
  have hr : rank (F.FieldK n) = d - 1 := by
    unfold rank; rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfinK]
  let u : Fin (rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun c ↦
    F.etaUnit hn_rt ⟨c.1, by omega⟩
  let idx : ℕ := (Subgroup.closure (Set.range u) ⊔ torsion (F.FieldK n)).relIndex
    (orderUnitsSubgroup (F.orderAlpha hn_rt) ⊔ torsion (F.FieldK n))
  obtain ⟨hreg_lo, _, hidx_le⟩ := hnReg n hn_Reg hn_rt
  have hreg_pos : 0 < regOfFamily u := lt_of_lt_of_le (by positivity) hreg_lo
  have hidx_pos : 0 < idx := by
    have hrel := regOfFamily_eq_relIndex_mul_orderRegulator (F.orderAlpha hn_rt)
      (fun c ↦ F.etaUnit_mem_orderUnitsSubgroup hn_rt ⟨c.1, by omega⟩)
    by_contra h0
    have hidx0 : idx = 0 := Nat.eq_zero_of_not_pos h0
    change regOfFamily u = (idx : ℝ) * orderRegulator (F.orderAlpha hn_rt) at hrel
    rw [hidx0, Nat.cast_zero, zero_mul] at hrel
    linarith
  have hidx_real_pos : (0 : ℝ) < (idx : ℝ) := by exact_mod_cast hidx_pos
  obtain ⟨_, b, hb_eq⟩ := F.exists_unit_exponents hn_rt hsol hreg_pos
  have hb_upper := hnb n hn_b hn_rt hsol hy2 hj b hb_eq
  -- Step 2: Lift into the splitting field `L := (F.polyQ n).SplittingField`
  let L := (F.polyQ n).SplittingField
  obtain ⟨σL, αL, hαL_root, hαL_emb⟩ := F.exists_realEmbedding_splittingField_polyQ hn_rt
  let s0 : L := if 0 ≤ r0 then 1 else -1
  let γ0 : L := s0 * ((αL j - αL k) / (αL j - αL l))
  let γRest : Fin (d - 1) → L := fun c ↦
    let ic : Fin d := ⟨c.1, by omega⟩
    let sc : L := if 0 ≤ F.eta n l ic / F.eta n k ic then 1 else -1
    sc * ((αL l - (F.G ic n : L)) / (αL k - (F.G ic n : L)))
  let γVec : Fin ((d - 1) + 1) → L := Fin.cons γ0 γRest
  let bVec : Fin ((d - 1) + 1) → ℤ := Fin.cons (idx : ℤ) b
  have hσL_γ0 : σL γ0 = |r0| := by
    dsimp [γ0, s0, r0]
    split_ifs with h0
    · simp [hαL_emb, abs_of_nonneg h0]
    · simp [hαL_emb, abs_of_neg (not_le.mp h0)]
  have hσL_γRest : ∀ c : Fin (d - 1), σL (γRest c) =
      |F.eta n l ⟨c.1, by omega⟩ / F.eta n k ⟨c.1, by omega⟩| := by
    intro c
    simp only [γRest, map_mul, apply_ite σL, map_one, map_neg, map_div₀, map_sub,
      map_intCast, hαL_emb]
    change (if 0 ≤ F.eta n l ⟨c.1, by omega⟩ / F.eta n k ⟨c.1, by omega⟩ then (1 : ℝ) else -1) *
      (F.eta n l ⟨c.1, by omega⟩ / F.eta n k ⟨c.1, by omega⟩) =
      |F.eta n l ⟨c.1, by omega⟩ / F.eta n k ⟨c.1, by omega⟩|
    split_ifs with hc
    · rw [one_mul, abs_of_nonneg hc]
    · rw [neg_one_mul, abs_of_neg (not_le.mp hc)]
  have hjk : j ≠ k := by
    dsimp [k]; split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;>
      dsimp at this <;> omega
  have hjl : j ≠ l := by
    dsimp [l]; split_ifs with h <;> intro heq <;> have := congrArg Fin.val heq <;>
      dsimp at this <;> omega
  have hα_inj : Function.Injective (F.approxRoot n) := by
    intro p q hpq
    by_contra hpq'
    have hG_ne : F.G p n ≠ F.G q n := fun h ↦ hpq' ((F.rootThreshold_spec hn_rt).1 h)
    have hG1 : (1 : ℝ) ≤ |(F.G p n : ℝ) - (F.G q n : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hG_ne)
    have hp_G := F.abs_approxRoot_sub_G_le hn_rt p
    have hq_G := F.abs_approxRoot_sub_G_le hn_rt q
    have htri := abs_sub ((F.G p n : ℝ) - F.approxRoot n p) ((F.G q n : ℝ) - F.approxRoot n q)
    rw [hpq, sub_sub_sub_cancel_right] at htri
    rw [abs_sub_comm] at hp_G
    rw [abs_sub_comm] at hq_G
    rw [hpq] at hp_G
    linarith
  have hγVec_pos : ∀ m : Fin ((d - 1) + 1), 0 < σL (γVec m) := by
    intro m
    refine Fin.cases (motive := fun m ↦ 0 < σL (γVec m)) ?_ ?_ m
    · simp only [γVec, Fin.cons_zero, hσL_γ0]
      exact abs_pos.mpr (div_ne_zero
        (sub_ne_zero.mpr fun h ↦ hjk (hα_inj h))
        (sub_ne_zero.mpr fun h ↦ hjl (hα_inj h)))
    · intro c
      dsimp only [γVec]
      rw [Fin.cons_succ, hσL_γRest]
      exact abs_pos.mpr (div_ne_zero
        (F.eta_ne_zero hn_rt l ⟨c.1, by omega⟩)
        (F.eta_ne_zero hn_rt k ⟨c.1, by omega⟩))
  have hΛ_sum : (∑ m : Fin ((d - 1) + 1), (bVec m : ℝ) * Real.log (σL (γVec m))) =
      (idx : ℝ) * Λ := by
    rw [Fin.sum_univ_succ]
    simp only [bVec, γVec, Fin.cons_zero, Fin.cons_succ, Int.cast_natCast, hσL_γ0, hσL_γRest]
    have hβ_log : (idx : ℝ) * Real.log |F.betaConj n x y l / F.betaConj n x y k| =
        ∑ c : Fin (d - 1), (b c : ℝ) *
          Real.log |F.eta n l ⟨c.1, by omega⟩ / F.eta n k ⟨c.1, by omega⟩| := by
      have hl := hb_eq l
      have hk := hb_eq k
      rw [abs_div, Real.log_div (abs_ne_zero.mpr (F.betaConj_ne_zero hn_rt hsol l))
        (abs_ne_zero.mpr (F.betaConj_ne_zero hn_rt hsol k)), hl, hk, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [abs_div, Real.log_div
        (abs_ne_zero.mpr (F.eta_ne_zero hn_rt l ⟨c.1, by omega⟩))
        (abs_ne_zero.mpr (F.eta_ne_zero hn_rt k ⟨c.1, by omega⟩))]
      field_simp [hidx_real_pos.ne']
      ring
    dsimp [Λ]
    linarith
  have hΛ_sum_ne : (∑ m : Fin ((d - 1) + 1), (bVec m : ℝ) * Real.log (σL (γVec m))) ≠ 0 := by
    rw [hΛ_sum]
    exact mul_ne_zero hidx_real_pos.ne' (abs_pos.mp hΛ_pos)
  -- Step 3: Apply `Real.bakerWustholz_linearForm_log` and bound all three factors
  have : NumberField L := ⟨⟩
  have hBW := Real.bakerWustholz_linearForm_log σL (by omega : 1 ≤ (d - 1) + 1)
    γVec hγVec_pos bVec hΛ_sum_ne
  rw [hΛ_sum] at hBW
  have hfinL_pos : 1 ≤ Module.finrank ℚ L := Module.finrank_pos
  have hfinL_le : Module.finrank ℚ L ≤ d.factorial := by
    have hmonic : (F.polyQ n).Monic :=
      (thueSplitUnivar_monic (by omega) F.G n).map (Int.castRingHom ℚ)
    have hdegQ : (F.polyQ n).natDegree = d := by
      rw [polyQ_def]
      rw [(thueSplitUnivar_monic (by omega) F.G n).natDegree_map, natDegree_thueSplitUnivar]
    exact finrank_splittingField_le_factorial d (F.polyQ n) hmonic.ne_zero (le_of_eq hdegQ)
  have hconst_le : NumberField.bakerWustholzConst ((d - 1) + 1) (Module.finrank ℚ L) ≤
      NumberField.bakerWustholzConst d d.factorial := by
    have hd_eq : (d - 1) + 1 = d := by omega
    rw [hd_eq]
    have h1 : (Module.finrank ℚ L : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast hfinL_le
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hfinL_ge1 : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := by exact_mod_cast hfinL_pos
    have hfinL_nn : (0 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    simp only [NumberField.bakerWustholzConst_def]
    gcongr
    exact Real.log_nonneg (by
      have h := mul_le_mul hd_ge1 hfinL_ge1 zero_le_one hd_pos.le
      linarith only [h])
  -- Bound modified heights `bakerModifiedHeight (Complex.ofRealHom.comp σL) (γVec m) ≤ Cmod * n`
  have hmod_le : ∀ m : Fin ((d - 1) + 1),
      NumberField.bakerModifiedHeight (Complex.ofRealHom.comp σL) (γVec m) ≤ Cmod * (n : ℝ) :=
    bakerModifiedHeight_gammaVec_le F σL αL hn_rt hn_1 hαL_root hαL_emb
      hCh hCG_ge1 hCG_pos hBEnt_pos (fun i ↦ hnh n hn_h (αL i) (hαL_root i))
      (fun i ↦ (Finset.le_sup' cG (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
      (fun i m hm ↦ by simpa using hnG i m hm)
      (fun i ↦ (Finset.le_sup (Finset.mem_univ i)).trans hn_G)
      (fun p ↦ (Finset.le_sup' cEnt (Finset.mem_univ p)).trans (le_add_of_nonneg_left zero_le_one))
      (fun p m hm ↦ by simpa using hnEnt p m hm)
      (fun p ↦ (Finset.le_sup (Finset.mem_univ p)).trans hn_Ent)
      hjk hjl γVec rfl (fun c ↦ rfl) hγVec_pos
  -- Bound `Real.log (bakerCoeffBound bVec)`
  have hb_coeff_le : ∀ m : Fin ((d - 1) + 1),
      |(bVec m : ℝ)| ≤ (3 * Ccoeff + 4) * (n : ℝ) ^ (d - 2) * Real.log |(y : ℝ)| := by
    have hidx_bound : (idx : ℝ) ≤ cI * (n : ℝ) ^ (d - 2) := hidx_le
    have hCbcI_pos : 0 < Cb * cI := mul_pos hCb hcI
    have h2cI_le : 2 * cI ≤ 3 * Ccoeff + 4 := by
      dsimp [Ccoeff]; linarith only [hcI, hCbcI_pos]
    have h3CbcI_le : 3 * Cb * cI ≤ 3 * Ccoeff + 4 := by
      dsimp [Ccoeff]; linarith only [hcI]
    intro m
    refine Fin.cases (motive := fun m ↦ |(bVec m : ℝ)| ≤
        (3 * Ccoeff + 4) * (n : ℝ) ^ (d - 2) * Real.log |(y : ℝ)|) ?_ ?_ m
    · simp only [bVec, Fin.cons_zero, Int.cast_natCast, abs_of_pos hidx_real_pos]
      have hpow_nn : 0 ≤ (n : ℝ) ^ (d - 2) := pow_nonneg hn_pos.le (d - 2)
      calc (idx : ℝ) ≤ (2 * cI) * (n : ℝ) ^ (d - 2) * (1 / 2 : ℝ) := by linarith
        _ ≤ (3 * Ccoeff + 4) * (n : ℝ) ^ (d - 2) * Real.log |(y : ℝ)| := by gcongr
    · intro c
      dsimp only [bVec]
      rw [Fin.cons_succ]
      have hc1 := hb_upper c
      rw [div_le_iff₀ hidx_real_pos] at hc1
      have hlogy_plus1 : Real.log |(y : ℝ)| + 1 ≤ 3 * Real.log |(y : ℝ)| := by linarith
      calc |(b c : ℝ)| ≤ Cb * (Real.log |(y : ℝ)| + 1) * (idx : ℝ) := hc1
        _ ≤ Cb * (3 * Real.log |(y : ℝ)|) * (cI * (n : ℝ) ^ (d - 2)) := by
            gcongr
        _ = (3 * Cb * cI) * (n : ℝ) ^ (d - 2) * Real.log |(y : ℝ)| := by ring
        _ ≤ (3 * Ccoeff + 4) * (n : ℝ) ^ (d - 2) * Real.log |(y : ℝ)| := by gcongr
  obtain ⟨bv, hbv⟩ : ∃ bv : Fin ((d - 1) + 1) → ℤ, bv = bVec := ⟨bVec, rfl⟩
  have hlogB_le : Real.log (NumberField.bakerCoeffBound bVec) ≤
      (Real.log (3 * Ccoeff + 4) + 2 * (d : ℝ) + 2) *
        ((n : ℝ) + Real.log (Real.log |(y : ℝ)|)) := by
    rw [← hbv] at hb_coeff_le ⊢
    exact log_bakerCoeffBound_upper bv hCcoeff_pos hn_ge2 hlogy_ge hd hb_coeff_le
  -- Step 4: Upper bound `Real.log |(idx : ℝ) * Λ| ≤ -Real.log |(y : ℝ)|`
  have hlogΛ_upper : Real.log |(idx : ℝ) * Λ| ≤ -Real.log |(y : ℝ)| := by
    have hidxΛ_pos : 0 < |(idx : ℝ) * Λ| :=
      abs_pos.mpr (mul_ne_zero hidx_real_pos.ne' (abs_pos.mp hΛ_pos))
    have hidx_bound : (idx : ℝ) ≤ cI * (n : ℝ) ^ (d - 2) := hidx_le
    have hidxΛ_le : |(idx : ℝ) * Λ| ≤ 1 / |(y : ℝ)| := by
      rw [abs_mul, abs_of_pos hidx_real_pos]
      have hpow_le : cI * (n : ℝ) ^ (d - 2) ≤ (F.topRoot ^ 2) ^ n := hnPow n hn_Pow
      have hy_sq : |(y : ℝ)| ≤ |(y : ℝ)| ^ 2 := by
        calc |(y : ℝ)| = |(y : ℝ)| * 1 := (mul_one _).symm
          _ ≤ |(y : ℝ)| * |(y : ℝ)| := mul_le_mul_of_nonneg_left (by linarith) hy_pos.le
          _ = |(y : ℝ)| ^ 2 := (sq _).symm
      have hpow_ne : (F.topRoot ^ 2) ^ n ≠ 0 := (pow_pos (sq_pos_of_pos hγ_pos) n).ne'
      calc (idx : ℝ) * |Λ|
          ≤ (cI * (n : ℝ) ^ (d - 2)) * (1 / (|(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n)) :=
            mul_le_mul hidx_bound hΛ_le hΛ_pos.le (by positivity)
        _ ≤ (F.topRoot ^ 2) ^ n * (1 / (|(y : ℝ)| ^ 2 * (F.topRoot ^ 2) ^ n)) := by gcongr
        _ = 1 / |(y : ℝ)| ^ 2 := by field_simp [hy_pos.ne', hpow_ne]
        _ ≤ 1 / |(y : ℝ)| := one_div_le_one_div_of_le hy_pos hy_sq
    have h1 := Real.log_le_log hidxΛ_pos hidxΛ_le
    rwa [one_div, Real.log_inv] at h1
  -- Step 5: Combine Baker–Wüstholz lower bound with `hlogΛ_upper`
  have hprod_mod : (∏ m : Fin ((d - 1) + 1),
      NumberField.bakerModifiedHeight (Complex.ofRealHom.comp σL) (γVec m)) ≤
      Cmod ^ d * (n : ℝ) ^ d := by
    calc (∏ m : Fin ((d - 1) + 1),
          NumberField.bakerModifiedHeight (Complex.ofRealHom.comp σL) (γVec m))
        ≤ ∏ _m : Fin ((d - 1) + 1), (Cmod * (n : ℝ)) := by
          gcongr with m _
          · intro m _; exact NumberField.bakerModifiedHeight_nonneg _ _
          · exact hmod_le m
      _ = (Cmod * (n : ℝ)) ^ ((d - 1) + 1) := by simp
      _ = Cmod ^ d * (n : ℝ) ^ d := by
          have hd_eq : (d - 1) + 1 = d := by omega
          rw [hd_eq, mul_pow]
  have hlogy_ineq : Real.log |(y : ℝ)| ≤
      CBW * (n : ℝ) ^ d * ((n : ℝ) + Real.log (Real.log |(y : ℝ)|)) := by
    have h1 : Real.log |(y : ℝ)| ≤
        NumberField.bakerWustholzConst ((d - 1) + 1) (Module.finrank ℚ L) *
          (∏ m, NumberField.bakerModifiedHeight (Complex.ofRealHom.comp σL) (γVec m)) *
          Real.log (NumberField.bakerCoeffBound bVec) := by
      linarith [hBW, hlogΛ_upper]
    have h2 : NumberField.bakerWustholzConst ((d - 1) + 1) (Module.finrank ℚ L) *
          (∏ m, NumberField.bakerModifiedHeight (Complex.ofRealHom.comp σL) (γVec m)) *
          Real.log (NumberField.bakerCoeffBound bVec) ≤
        CBW * (n : ℝ) ^ d * ((n : ℝ) + Real.log (Real.log |(y : ℝ)|)) := by
      have hone_le_B : 1 ≤ NumberField.bakerCoeffBound bVec := by
        rw [NumberField.bakerCoeffBound_def]
        exact le_max_of_le_left (Real.one_le_exp zero_le_one)
      have hlogB_nn : 0 ≤ Real.log (NumberField.bakerCoeffBound bVec) :=
        Real.log_nonneg hone_le_B
      have hprod_nn :
          0 ≤ ∏ m, NumberField.bakerModifiedHeight (Complex.ofRealHom.comp σL) (γVec m) :=
        Finset.prod_nonneg fun m _ ↦ NumberField.bakerModifiedHeight_nonneg _ _
      calc NumberField.bakerWustholzConst ((d - 1) + 1) (Module.finrank ℚ L) *
            (∏ m, NumberField.bakerModifiedHeight (Complex.ofRealHom.comp σL) (γVec m)) *
            Real.log (NumberField.bakerCoeffBound bVec)
          ≤ NumberField.bakerWustholzConst d d.factorial *
              (Cmod ^ d * (n : ℝ) ^ d) *
              ((Real.log (3 * Ccoeff + 4) + 2 * (d : ℝ) + 2) *
                ((n : ℝ) + Real.log (Real.log |(y : ℝ)|))) :=
            mul_le_mul (mul_le_mul hconst_le hprod_mod hprod_nn
              (NumberField.bakerWustholzConst_nonneg _ _)) hlogB_le hlogB_nn
              (mul_nonneg (NumberField.bakerWustholzConst_nonneg _ _) (by positivity))
        _ = CBW * (n : ℝ) ^ d * ((n : ℝ) + Real.log (Real.log |(y : ℝ)|)) := by
            dsimp [CBW]; ring
    exact h1.trans h2
  -- Step 6: Deduce `log |y| ≤ max (16 * CBW^2) (2 * CBW) * n ^ (2 * d)`
  have hsqrt := log_le_two_sqrt hlogy_pos
  have hlogy_sqrt : Real.log |(y : ℝ)| ≤
      CBW * (n : ℝ) ^ (d + 1) + 2 * CBW * (n : ℝ) ^ d * Real.sqrt (Real.log |(y : ℝ)|) := by
    calc Real.log |(y : ℝ)|
        ≤ CBW * (n : ℝ) ^ d * ((n : ℝ) + Real.log (Real.log |(y : ℝ)|)) := hlogy_ineq
      _ ≤ CBW * (n : ℝ) ^ d * ((n : ℝ) + 2 * Real.sqrt (Real.log |(y : ℝ)|)) := by gcongr
      _ = CBW * (n : ℝ) ^ (d + 1) + 2 * CBW * (n : ℝ) ^ d * Real.sqrt (Real.log |(y : ℝ)|) := by
          rw [pow_succ]; ring
  rcases le_or_gt (Real.sqrt (Real.log |(y : ℝ)|)) (4 * CBW * (n : ℝ) ^ d) with hle | hgt
  · have hsq : Real.log |(y : ℝ)| = Real.sqrt (Real.log |(y : ℝ)|) ^ 2 :=
      (Real.sq_sqrt hlogy_pos.le).symm
    calc Real.log |(y : ℝ)| = Real.sqrt (Real.log |(y : ℝ)|) ^ 2 := hsq
      _ ≤ (4 * CBW * (n : ℝ) ^ d) ^ 2 := by gcongr
      _ = (16 * CBW ^ 2) * (n : ℝ) ^ (2 * d) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm d 2]; norm_num
      _ ≤ max (16 * CBW ^ 2) (2 * CBW) * (n : ℝ) ^ (2 * d) := by gcongr; exact le_max_left _ _
  · have hhalf : 2 * CBW * (n : ℝ) ^ d * Real.sqrt (Real.log |(y : ℝ)|) ≤
        (1 / 2 : ℝ) * Real.log |(y : ℝ)| := by
      have hsq : Real.log |(y : ℝ)| = Real.sqrt (Real.log |(y : ℝ)|) ^ 2 :=
        (Real.sq_sqrt hlogy_pos.le).symm
      calc 2 * CBW * (n : ℝ) ^ d * Real.sqrt (Real.log |(y : ℝ)|)
          ≤ ((1 / 2 : ℝ) * Real.sqrt (Real.log |(y : ℝ)|)) * Real.sqrt (Real.log |(y : ℝ)|) :=
            mul_le_mul_of_nonneg_right (by linarith only [hgt]) (Real.sqrt_nonneg _)
        _ = (1 / 2 : ℝ) * Real.sqrt (Real.log |(y : ℝ)|) ^ 2 := by ring
        _ = (1 / 2 : ℝ) * Real.log |(y : ℝ)| := by rw [← hsq]
    have hd_le : d + 1 ≤ 2 * d := by omega
    have hnpow : (n : ℝ) ^ (d + 1) ≤ (n : ℝ) ^ (2 * d) :=
      pow_le_pow_right₀ (by linarith) hd_le
    calc Real.log |(y : ℝ)|
        ≤ 2 * CBW * (n : ℝ) ^ (d + 1) := by linarith
      _ ≤ (2 * CBW) * (n : ℝ) ^ (2 * d) := by gcongr
      _ ≤ max (16 * CBW ^ 2) (2 * CBW) * (n : ℝ) ^ (2 * d) := by gcongr; exact le_max_right _ _

/-! ### Theorem 1 and Corollary 2 (`main.tex:132–161`) -/

/-- For every fixed $n \in \mathbb{N}$ such that $f_n(X, 1)$ is irreducible over $\mathbb{Q}$,
the Thue equation $f_n(x, y) = \pm 1$ has only finitely many solutions $(x, y) \in \mathbb{Z}^2$
(special case of `SplitRecurrenceFamily.finite_thueSplitEval_solutions`). -/
theorem finite_solutions_of_irreducible_polyQ {n : ℕ} (hirr : Irreducible (F.polyQ n)) :
    {p : ℤ × ℤ | |thueSplitEval d F.G n p.1 p.2| = 1}.Finite :=
  finite_solutions_of_monic_irreducible_factor F.hd F.G n
    (thueSplitUnivar_monic (by have := F.hd; omega) F.G n)
    (by rw [natDegree_thueSplitUnivar]; have := F.hd; omega)
    hirr dvd_rfl

/-- **Theorem 1 (`thm:main`) for $n \ge \text{rootThreshold}$**: there exists an effectively
computable constant $\kappa > 0$ such that every solution $(x, y, n)$ of $f_n(x, y) = \pm 1$
with $n \ge \text{rootThreshold}$ and $|y| \ge 2$ satisfies
$\max\{\log|x|, \log|y|, n\} \le \kappa$. -/
theorem main_theorem_large_n :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} {x y : ℤ},
      F.rootThreshold ≤ n → |thueSplitEval d F.G n x y| = 1 → 2 ≤ |y| →
      max (max (Real.log |(x : ℝ)|) (Real.log |(y : ℝ)|)) (n : ℝ) ≤ κ := by
  have hd := F.hd
  obtain ⟨Cpoly, hCpoly, nPoly, hnPoly⟩ := F.log_abs_y_poly_upper
  obtain ⟨Cexp, hCexp, nExp, hnExp⟩ := F.double_exp_lower_bound
  have hγ_pos : 0 < F.topRoot := zero_lt_one.trans F.one_le_anteRoot_and_one_lt_topRoot.2
  have hante_pos : 0 < F.anteRoot :=
    lt_of_lt_of_le zero_lt_one F.one_le_anteRoot_and_one_lt_topRoot.1
  have hante_lt_top : F.anteRoot < F.topRoot := by
    change F.γ ⟨d - 3, by omega⟩ < F.γ ⟨d - 1, by omega⟩
    rw [← F.γ_penult_eq_last]
    exact F.γ_lt_of_lt_of_lt_sub_two (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)
  have hratio_gt1 : 1 < F.topRoot / F.anteRoot := (one_lt_div hante_pos).mpr hante_lt_top
  obtain ⟨nContra, hnContra⟩ :=
    exists_const_mul_pow_le_pow (3 * d - 4) (show 0 < (2 * Cpoly) / Cexp by positivity) hratio_gt1
  let Nmax : ℕ := max (max (max F.rootThreshold nPoly) (max nExp nContra)) 1
  have hno_sol : ∀ n ≥ Nmax, ∀ {x y : ℤ},
      |thueSplitEval d F.G n x y| = 1 → 2 ≤ |y| → False := by
    intro n hn x y hsol hy2
    have hL := le_of_max_le_left hn
    have hn_1 : 1 ≤ n := le_of_max_le_right hn
    have hn_poly : nPoly ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hL)
    have hn_exp : nExp ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hL)
    have hn_con : nContra ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hL)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_1
    have hup := hnPoly n hn_poly hsol hy2
    have hlo := hnExp n hn_exp hsol hy2
    have hpow := hnContra n hn_con
    have hzpow : (n : ℝ) ^ (-((d : ℤ) - 4)) = ((n : ℝ) ^ (d - 4))⁻¹ := by
      have hexp : -((d : ℤ) - 4) = -((d - 4 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_neg, zpow_natCast]
    rw [hzpow] at hlo
    have hmul_lo : Cexp * (F.topRoot / F.anteRoot) ^ n ≤
        Real.log |(y : ℝ)| * (n : ℝ) ^ (d - 4) := by
      rw [← div_le_iff₀ (pow_pos hn_pos (d - 4))]
      calc Cexp * (F.topRoot / F.anteRoot) ^ n / (n : ℝ) ^ (d - 4)
          = Cexp * ((n : ℝ) ^ (d - 4))⁻¹ * (F.topRoot / F.anteRoot) ^ n := by ring
        _ ≤ Real.log |(y : ℝ)| := hlo
    have hpow_split : (n : ℝ) ^ (3 * d - 4) = (n : ℝ) ^ (2 * d) * (n : ℝ) ^ (d - 4) := by
      rw [← pow_add, show 2 * d + (d - 4) = 3 * d - 4 by omega]
    rw [hpow_split] at hpow
    have hlt : Cpoly * (n : ℝ) ^ (2 * d) * (n : ℝ) ^ (d - 4) <
        Cexp * (F.topRoot / F.anteRoot) ^ n := by
      have h1 : (2 * Cpoly) * (n : ℝ) ^ (2 * d) * (n : ℝ) ^ (d - 4) ≤
          Cexp * (F.topRoot / F.anteRoot) ^ n := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hCexp] at hpow
        linarith
      have hpos_term : 0 < Cpoly * (n : ℝ) ^ (2 * d) * (n : ℝ) ^ (d - 4) := by positivity
      linarith
    have hup2 : Real.log |(y : ℝ)| * (n : ℝ) ^ (d - 4) ≤
        Cpoly * (n : ℝ) ^ (2 * d) * (n : ℝ) ^ (d - 4) :=
      mul_le_mul_of_nonneg_right hup (by positivity)
    linarith
  choose cG hcG nG hnG using fun i : Fin d ↦ G_isBigO F i
  have hfin_d : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let CG : ℝ := 1 + Finset.univ.sup' hfin_d cG
  have hCG_pos : 0 < CG := by
    obtain ⟨i, hi⟩ := hfin_d; have := hcG i; have := Finset.le_sup' cG hi; dsimp [CG]; linarith
  have hx_bound : ∀ {n : ℕ} {x y : ℤ}, |thueSplitEval d F.G n x y| = 1 → 2 ≤ |y| →
      ∃ i : Fin d, |(x : ℝ)| ≤ (|(F.G i n : ℝ)| + 2) * |(y : ℝ)| := by
    intro n x y hsol hy2
    have h2R : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy2
    have hy_pos : (0 : ℝ) < |(y : ℝ)| := by linarith
    by_contra! hall
    have hall' : ∀ i : Fin d, 2 * |(y : ℝ)| < |(x : ℝ) - (F.G i n : ℝ) * (y : ℝ)| := by
      intro i
      have h1 := hall i
      have htri := abs_sub_abs_le_abs_sub (x : ℝ) ((F.G i n : ℝ) * (y : ℝ))
      rw [abs_mul] at htri
      linarith
    have hprod_gt : (2 * |(y : ℝ)|) ^ d < ∏ i : Fin d, |(x : ℝ) - (F.G i n : ℝ) * (y : ℝ)| := by
      have hcard : (2 * |(y : ℝ)|) ^ d = ∏ _i : Fin d, (2 * |(y : ℝ)|) := by simp
      let i₀ : Fin d := ⟨0, by omega⟩
      have hrest : (∏ _i ∈ Finset.univ.erase i₀, (2 * |(y : ℝ)|)) ≤
          ∏ i ∈ Finset.univ.erase i₀, |(x : ℝ) - (F.G i n : ℝ) * (y : ℝ)| := by
        gcongr with i _
        exact (hall' i).le
      have h1 := hall' i₀
      have h0 : 0 < ∏ _i ∈ Finset.univ.erase i₀, (2 * |(y : ℝ)|) :=
        Finset.prod_pos fun _ _ ↦ by positivity
      rw [hcard, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      nlinarith
    have hpow16 : (16 : ℝ) * |(y : ℝ)| ^ d ≤ (2 * |(y : ℝ)|) ^ d := by
      rw [mul_pow]
      have h2d : (16 : ℝ) ≤ (2 : ℝ) ^ d := by
        have : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
        norm_num at this; exact this
      exact mul_le_mul_of_nonneg_right h2d (by positivity)
    have hprod_eq : |(∏ i : Fin d, (x - F.G i n * y) : ℤ)| ≤ |y| ^ d + 1 := by
      rw [thueSplitEval_def] at hsol
      have htri := abs_sub_abs_le_abs_sub (∏ i : Fin d, (x - F.G i n * y)) (y ^ d)
      rw [abs_pow] at htri
      linarith
    have hprod_eqR : ∏ i : Fin d, |(x : ℝ) - (F.G i n : ℝ) * (y : ℝ)| ≤ |(y : ℝ)| ^ d + 1 := by
      have h1 : (|(∏ i : Fin d, (x - F.G i n * y) : ℤ)| : ℝ) ≤ |(y : ℝ)| ^ d + 1 := by
        exact_mod_cast hprod_eq
      rw [Int.cast_prod, Finset.abs_prod] at h1
      simpa only [Int.cast_sub, Int.cast_mul] using h1
    have hy_pow_ge1 : (1 : ℝ) ≤ |(y : ℝ)| ^ d := one_le_pow₀ (by linarith)
    linarith
  have hfin_union : (⋃ m ∈ Finset.range Nmax,
      if F.rootThreshold ≤ m then
        {p : ℤ × ℤ | |thueSplitEval d F.G m p.1 p.2| = 1}
      else ∅).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun m _ ↦ ?_
    split_ifs with hm
    · exact F.finite_solutions_of_irreducible_polyQ (F.irreducible_polyQ hm)
    · exact Set.finite_empty
  let Sfin : Finset (ℤ × ℤ) := hfin_union.toFinset
  let By : ℝ := 1 + if hS : Sfin.Nonempty then
    max 0 (Sfin.sup' hS (fun p : ℤ × ℤ ↦ Real.log |(p.2 : ℝ)|)) else 0
  have hBy_nn : 0 ≤ By := by
    dsimp [By]
    split_ifs with hS
    · have := le_max_left 0 (Sfin.sup' hS (fun p : ℤ × ℤ ↦ Real.log |(p.2 : ℝ)|)); linarith
    · norm_num
  have hNmax_pos : 0 < Nmax := by dsimp [Nmax]; omega
  let rowMaxG : ℕ → ℝ := fun m ↦ Finset.univ.sup' hfin_d (fun i : Fin d ↦ |(F.G i m : ℝ)|)
  let Gmax : ℝ := 1 + (Finset.range Nmax).sup' ⟨0, Finset.mem_range.mpr hNmax_pos⟩ rowMaxG
  have hGmax_pos : 0 < Gmax := by
    have h0_mem : 0 ∈ Finset.range Nmax := Finset.mem_range.mpr hNmax_pos
    obtain ⟨i, hi⟩ := hfin_d
    have h1 : |(F.G i 0 : ℝ)| ≤ rowMaxG 0 :=
      Finset.le_sup' (f := fun k : Fin d ↦ |(F.G k 0 : ℝ)|) hi
    have h2 : rowMaxG 0 ≤ (Finset.range Nmax).sup' ⟨0, Finset.mem_range.mpr hNmax_pos⟩ rowMaxG :=
      Finset.le_sup' (f := rowMaxG) h0_mem
    have hnn : 0 ≤ |(F.G i 0 : ℝ)| := abs_nonneg _
    dsimp [Gmax]; linarith
  let κ : ℝ := Real.log (Gmax + 2) + By + (Nmax : ℝ) + 1
  have hκ_pos : 0 < κ := by
    have h1 : 0 < Real.log (Gmax + 2) := Real.log_pos (by linarith)
    positivity
  refine ⟨κ, hκ_pos, fun {n x y} hn_rt hsol hy2 ↦ ?_⟩
  have hn_lt : n < Nmax := by
    by_contra hge
    exact hno_sol n (Nat.not_lt.mp hge) hsol hy2
  have hn_le : (n : ℝ) ≤ (Nmax : ℝ) := by exact_mod_cast hn_lt.le
  have hp_mem : (x, y) ∈ Sfin := by
    rw [hfin_union.mem_toFinset, Set.mem_iUnion₂]
    refine ⟨n, Finset.mem_range.mpr hn_lt, ?_⟩
    simp only [hn_rt, ↓reduceIte]
    exact hsol
  have hlogy_le : Real.log |(y : ℝ)| ≤ By := by
    have hS : Sfin.Nonempty := ⟨(x, y), hp_mem⟩
    have h1 := (Finset.le_sup' (f := fun p : ℤ × ℤ ↦ Real.log |(p.2 : ℝ)|) hp_mem).trans
      (le_max_right 0 _)
    dsimp [By]; simp only [hS, ↓reduceDIte]; linarith
  obtain ⟨i, hi_le⟩ := hx_bound hsol hy2
  have hGi_le : |(F.G i n : ℝ)| ≤ Gmax := by
    have h1 : |(F.G i n : ℝ)| ≤ rowMaxG n :=
      Finset.le_sup' (f := fun k : Fin d ↦ |(F.G k n : ℝ)|) (Finset.mem_univ i)
    have h2 : rowMaxG n ≤ (Finset.range Nmax).sup' ⟨0, Finset.mem_range.mpr hNmax_pos⟩ rowMaxG :=
      Finset.le_sup' (f := rowMaxG) (Finset.mem_range.mpr hn_lt)
    dsimp [Gmax]; linarith
  have h2R : (2 : ℝ) ≤ |(y : ℝ)| := by exact_mod_cast hy2
  have hy_pos : (0 : ℝ) < |(y : ℝ)| := by linarith
  have hx_pos : (0 : ℝ) < |(x : ℝ)| := by
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [thueSplitEval_def] at hsol
      simp only [zero_sub] at hsol
      rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin] at hsol
      have hy_pow : (2 : ℤ) ^ 4 ≤ |y| ^ d :=
        (pow_le_pow_right₀ (by norm_num) hd).trans (pow_le_pow_left₀ (by norm_num) hy2 d)
      have hprod_y : (∏ i : Fin d, (F.G i n * y)) = (∏ i : Fin d, F.G i n) * y ^ d := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hprod_ge : |y| ^ d ≤ |(-1 : ℤ) ^ d * (∏ i : Fin d, (F.G i n * y)) - y ^ d| := by
        rw [hprod_y]
        by_cases hG0 : ∏ i : Fin d, F.G i n = 0
        · rw [hG0, zero_mul, mul_zero, zero_sub, abs_neg, abs_pow]
        · have hy_d_pos : 0 < |y| ^ d := pow_pos (by omega) d
          have h1 : 1 ≤ |∏ i : Fin d, F.G i n| := Int.one_le_abs hG0
          rw [← mul_assoc, ← sub_one_mul, abs_mul, abs_pow]
          have hfac_ge : 1 ≤ |(-1 : ℤ) ^ d * (∏ i : Fin d, F.G i n) - 1| := by
            have hne1 : (-1 : ℤ) ^ d * (∏ i : Fin d, F.G i n) - 1 ≠ 0 := by
              intro heq
              have hdiv : |∏ i : Fin d, F.G i n| = 1 := by
                have h2 := congrArg abs (sub_eq_zero.mp heq)
                rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h2
                exact h2
              have hsub : Finset.univ.image (fun i : Fin d ↦ F.G i n) ⊆ ({-1, 1} : Finset ℤ) := by
                intro z hz
                rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
                have hdvd : |F.G i n| ∣ |∏ k : Fin d, F.G k n| := by
                  rw [Finset.abs_prod]
                  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
                rw [hdiv] at hdvd
                have hdvd' : ((F.G i n).natAbs : ℤ) ∣ (1 : ℤ) := by
                  simpa [Int.natAbs_abs] using hdvd
                have hnat1 : (F.G i n).natAbs = 1 :=
                  Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hdvd')
                rcases Int.natAbs_eq_iff.mp hnat1 with h | h <;> simp [h]
              have hcard := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ (F.rootThreshold_spec hn_rt).1,
                Finset.card_univ, Fintype.card_fin] at hcard
              have hle2 : ({-1, 1} : Finset ℤ).card ≤ 2 := by decide
              omega
            exact Int.one_le_abs hne1
          nlinarith
      omega
    · exact abs_pos.mpr (Int.cast_ne_zero.mpr hx0)
  have hlogx_le : Real.log |(x : ℝ)| ≤ Real.log (Gmax + 2) + By := by
    have hmul_le : |(x : ℝ)| ≤ (Gmax + 2) * |(y : ℝ)| :=
      hi_le.trans (mul_le_mul_of_nonneg_right (by linarith) hy_pos.le)
    have h1 := Real.log_le_log hx_pos hmul_le
    rw [Real.log_mul (by positivity) hy_pos.ne'] at h1
    linarith
  have hlogG_nn : 0 ≤ Real.log (Gmax + 2) := Real.log_nonneg (by linarith)
  refine max_le (max_le ?_ ?_) ?_ <;> dsimp [κ] <;> linarith

/-- **Theorem 1 (`thm:main`, `main.tex:132–148`)**: let $G_1, \dots, G_d$ be $d \ge 4$ simple
linearly recurrent integer sequences satisfying Conditions (1)–(3) of Theorem 1
(`SplitRecurrenceFamily d`). Then there exists an effectively computable constant $\kappa > 0$
such that every solution $(x, y, n) \in \mathbb{Z}^2 \times \mathbb{N}$ of $f_n(x, y) = \pm 1$
with $|y| \ge 2$ satisfies $\max\{\log|x|, \log|y|, n\} \le \kappa$. -/
theorem main_theorem :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} {x y : ℤ},
      |thueSplitEval d F.G n x y| = 1 → 2 ≤ |y| →
      max (max (Real.log |(x : ℝ)|) (Real.log |(y : ℝ)|)) (n : ℝ) ≤ κ := by
  obtain ⟨κ₁, hκ₁, hlarge⟩ := F.main_theorem_large_n
  have hfin_small : (⋃ m ∈ Finset.range F.rootThreshold,
      {p : ℤ × ℤ | |thueSplitEval d F.G m p.1 p.2| = 1}).Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun m _ ↦
      F.finite_thueSplitEval_solutions m
  let Ssmall : Finset (ℤ × ℤ) := hfin_small.toFinset
  by_cases hS : Ssmall.Nonempty
  · let Msmall : ℝ := max 0
      (Ssmall.sup' hS (fun p : ℤ × ℤ ↦ max (Real.log |(p.1 : ℝ)|) (Real.log |(p.2 : ℝ)|)))
    have hMsmall_nn : 0 ≤ Msmall := le_max_left 0 _
    let κ₂ : ℝ := Msmall + (F.rootThreshold : ℝ)
    refine ⟨max κ₁ κ₂, lt_of_lt_of_le hκ₁ (le_max_left _ _), fun {n x y} hsol hy2 ↦ ?_⟩
    by_cases hn_rt : F.rootThreshold ≤ n
    · exact (hlarge hn_rt hsol hy2).trans (le_max_left _ _)
    · push Not at hn_rt
      have hp_mem : (x, y) ∈ Ssmall := by
        rw [hfin_small.mem_toFinset, Set.mem_iUnion₂]
        exact ⟨n, Finset.mem_range.mpr hn_rt, hsol⟩
      have h1 := (Finset.le_sup'
        (f := fun p : ℤ × ℤ ↦ max (Real.log |(p.1 : ℝ)|) (Real.log |(p.2 : ℝ)|)) hp_mem).trans
        (le_max_right 0 _)
      have hn_le : (n : ℝ) ≤ (F.rootThreshold : ℝ) := by exact_mod_cast hn_rt.le
      refine (max_le (max_le ?_ ?_) ?_).trans (le_max_right _ _)
      · exact (le_max_left _ _).trans (h1.trans (le_add_of_nonneg_right (by positivity)))
      · exact (le_max_right _ _).trans (h1.trans (le_add_of_nonneg_right (by positivity)))
      · exact hn_le.trans (le_add_of_nonneg_left hMsmall_nn)
  · refine ⟨κ₁, hκ₁, fun {n x y} hsol hy2 ↦ ?_⟩
    by_cases hn_rt : F.rootThreshold ≤ n
    · exact hlarge hn_rt hsol hy2
    · push Not at hn_rt
      have hp_mem : (x, y) ∈ Ssmall := by
        rw [hfin_small.mem_toFinset, Set.mem_iUnion₂]
        exact ⟨n, Finset.mem_range.mpr hn_rt, hsol⟩
      exact absurd hp_mem (Finset.not_nonempty_iff_eq_empty.mp hS ▸ Finset.notMem_empty _)

/-- **Corollary 2 (`main.tex:151–161`)**: there exists an effectively computable
$n_0 \in \mathbb{N}$ such that for all $n \ge n_0$, the split Thue equation
$(x - G_1(n)\,y)\cdots(x - G_d(n)\,y) - y^d = \pm 1$ only has the trivial solutions
$\{(\pm 1, 0), \pm(G_1(n), 1), \dots, \pm(G_d(n), 1)\}$. -/
theorem eventually_only_trivialSolutions :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {x y : ℤ},
      |thueSplitEval d F.G n x y| = 1 → (x, y) ∈ trivialSolutions d F.G n := by
  obtain ⟨κ, _, hκ⟩ := F.main_theorem_large_n
  refine ⟨max F.rootThreshold (Nat.floor κ + 1), fun n hn x y hsol ↦ ?_⟩
  have hn_rt : F.rootThreshold ≤ n := le_of_max_le_left hn
  by_contra hnt
  have hy2 : 2 ≤ |y| := F.two_le_abs_y_of_not_mem_trivialSolutions hn_rt hsol hnt
  have hle : (n : ℝ) ≤ κ := (le_max_right _ _).trans (hκ hn_rt hsol hy2)
  have hgt : Nat.floor κ + 1 ≤ n := le_of_max_le_right hn
  have hgtR : (Nat.floor κ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hgt
  have hfl := Nat.lt_floor_add_one κ
  linarith

end SplitRecurrenceFamily

/-- **Baker–Wüstholz Lower Bound (`thm:bakerwholz`, `main.tex:718–729`)**: for a real embedding
$\sigma : K \to \mathbb{R}$ of a number field $K$ of degree $D = [K : \mathbb{Q}]$, $m \ge 1$
elements $\alpha_1, \dots, \alpha_m \in K$ with $\sigma(\alpha_i) > 0$, and integers
$b_1, \dots, b_m \in \mathbb{Z}$ such that $\Lambda = \sum_{i=1}^m b_i \log \sigma(\alpha_i) \ne 0$,
$$
  \log|\Lambda| \ge -c(m, D)\, h'(\alpha_1) \cdots h'(\alpha_m)\, h'(\mathbf{b}).
$$
(Reproduced directly from `Real.bakerWustholz_linearForm_log` in
`PaperLib.NumberTheory.DiophantineApproximation.BakerWustholz`.) -/
theorem baker_wustholz_thm
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℝ)
    {m : ℕ} (hm : 1 ≤ m) (α : Fin m → K) (hα : ∀ i, 0 < σ (α i)) (b : Fin m → ℤ)
    (hΛ : (∑ i, (b i : ℝ) * Real.log (σ (α i))) ≠ 0) :
    -(NumberField.bakerWustholzConst m (Module.finrank ℚ K) *
        (∏ i, NumberField.bakerModifiedHeight (Complex.ofRealHom.comp σ) (α i)) *
        Real.log (NumberField.bakerCoeffBound b)) ≤
      Real.log |∑ i, (b i : ℝ) * Real.log (σ (α i))| :=
  Real.bakerWustholz_linearForm_log σ hm α hα b hΛ

/-- Concrete instantiation of Theorem 1 (`thm:main`) on `exampleSplitRecurrenceFamily` ($d = 4$,
$G_1(n) = 0, G_2(n) = 3^n, G_3(n) = 10^n + 1, G_4(n) = 10^n + 2^n$). -/
theorem exampleSplitRecurrenceFamily_main_theorem :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {n : ℕ} {x y : ℤ},
      |thueSplitEval 4 exampleSplitRecurrenceFamily.G n x y| = 1 → 2 ≤ |y| →
      max (max (Real.log |(x : ℝ)|) (Real.log |(y : ℝ)|)) (n : ℝ) ≤ κ :=
  exampleSplitRecurrenceFamily.main_theorem

/-- Concrete instantiation of Corollary 2 on `exampleSplitRecurrenceFamily` ($d = 4$,
$G_1(n) = 0, G_2(n) = 3^n, G_3(n) = 10^n + 1, G_4(n) = 10^n + 2^n$). -/
theorem exampleSplitRecurrenceFamily_eventually_only_trivialSolutions :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {x y : ℤ},
      |thueSplitEval 4 exampleSplitRecurrenceFamily.G n x y| = 1 →
      (x, y) ∈ trivialSolutions 4 exampleSplitRecurrenceFamily.G n :=
  exampleSplitRecurrenceFamily.eventually_only_trivialSolutions

end Papers.arxiv_2406_01111
