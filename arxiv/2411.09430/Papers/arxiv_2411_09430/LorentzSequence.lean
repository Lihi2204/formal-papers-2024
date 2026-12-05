module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kiwerski, Paweł Kolwicz, "Direct
   sums and abstract Kadets--Klee properties", arXiv:2411.09430,
   https://arxiv.org/abs/2411.09430, DOI: https://doi.org/10.1016/j.bulsci.2025.103587. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09430.ClassicalWeakTopologies
public import TauCeti.Topology.Order.DecreasingRearrangement

import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Lorentz Sequence Spaces `d(w, p)` (Example 2.d.5)

Formalization of Lorentz sequence spaces `LorentzSeqSpace w hw p hp` (`1 ≤ p < ∞`) from
`arXiv:2411.09430` (`main.tex` lines 768--778): Abel summation rearrangement, triangle inequality,
`NormedSpace.Core`, `CompleteSpace`, and `IsBanachSequenceSpace ℕ`.
-/

public noncomputable section

namespace Papers.arxiv_2411_09430

open Filter Metric TopologicalSpace Topology
open Set hiding ext
open scoped ENNReal NNReal

private lemma completeSpace_of_seq {E : Type*} [NormedAddCommGroup E]
    (toSeq : E → ℕ → ℝ) (h_ext : ∀ x y : E, (∀ k, toSeq x k = toSeq y k) → x = y)
    (h_add : ∀ x y k, toSeq (x + y) k = toSeq x k + toSeq y k)
    (h_sub : ∀ x y k, toSeq (x - y) k = toSeq x k - toSeq y k)
    (h_bd : ∀ k, ∃ C : ℝ, 0 < C ∧ ∀ x : E, |toSeq x k| ≤ C * ‖x‖)
    (h_tail : ∀ (u : ℕ → E) (z : ℕ → ℝ), CauchySeq u →
      (∀ k, Tendsto (fun m ↦ toSeq (u m) k) atTop (𝓝 (z k))) → ∀ {ε : ℝ}, 0 < ε →
      ∃ N, ∀ n ≥ N, ∃ y : E, (∀ k, toSeq y k = z k - toSeq (u n) k) ∧ ‖y‖ ≤ ε) :
    CompleteSpace E := Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
  choose z hz using fun k ↦ cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨C, hC, hCk⟩ := h_bd k
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / C) (div_pos hε hC)
    exact ⟨N, fun m hm n hn ↦ by
      rw [Real.dist_eq, ← h_sub (u m) (u n) k]
      exact (hCk _).trans_lt ((lt_div_iff₀' hC).mp (by simpa [dist_eq_norm] using hN m hm n hn))⟩
  obtain ⟨N₁, hN₁⟩ := h_tail u z hu hz one_pos; obtain ⟨y₁, hy₁, _⟩ := hN₁ N₁ le_rfl
  refine ⟨y₁ + u N₁, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := h_tail u z hu hz (half_pos hε)
  refine ⟨N, fun n hn ↦ let ⟨y, hy, hyn⟩ := hN n hn; ?_⟩
  rw [dist_comm, dist_eq_norm, ← h_ext y (y₁ + u N₁ - u n) fun k ↦ by
    rw [hy, h_sub, h_add, hy₁]; ring]
  exact hyn.trans_lt (half_lt_self hε)

/-! ### Lorentz Sequence Space Definition and Banach Sequence Space Structure -/

/-- Membership predicate for the Lorentz sequence space `d(w, p)` (`main.tex` lines 768--778):
`|f|` is bounded above and `∑' n, (|f|^⋆ n)^p * w n < ∞`. -/
def MemLorentz (w : ℕ → ℝ) (p : ℝ) (f : ℕ → ℝ) : Prop :=
  BddAbove (Set.range fun i ↦ |f i|) ∧
    Summable fun n ↦ (TauCeti.decreasingRearrangement (fun i ↦ |f i|) n) ^ p * w n

@[simp] theorem memLorentz_iff {w : ℕ → ℝ} {p : ℝ} {f : ℕ → ℝ} :
    MemLorentz w p f ↔
      BddAbove (Set.range fun i ↦ |f i|) ∧
        Summable fun n ↦ (TauCeti.decreasingRearrangement (fun i ↦ |f i|) n) ^ p * w n :=
  Iff.rfl

/-- Boundedness of coordinates from `MemLorentz`. -/
theorem MemLorentz.bddAbove {w : ℕ → ℝ} {p : ℝ} {f : ℕ → ℝ} (h : MemLorentz w p f) :
    BddAbove (Set.range fun i ↦ |f i|) := h.1

/-- Summability of the weighted decreasing rearrangement series from `MemLorentz`. -/
theorem MemLorentz.summable {w : ℕ → ℝ} {p : ℝ} {f : ℕ → ℝ} (h : MemLorentz w p f) :
    Summable fun n ↦ (TauCeti.decreasingRearrangement (fun i ↦ |f i|) n) ^ p * w n := h.2

section LorentzHelpers
open TauCeti (decreasingRearrangement decreasingRearrangement_def decreasingRearrangement_nonneg
  le_decreasingRearrangement decreasingRearrangement_le_of_card_le decreasingRearrangement_zero
  lt_decreasingRearrangement_iff)

/-- Non-negativity of the `n`-th Lorentz series term. -/
theorem lorentz_term_nn {w : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {r : ℕ → ℝ}
    (_hr : BddAbove (Set.range r)) {p : ℝ} (n : ℕ) :
    0 ≤ (decreasingRearrangement r n) ^ p * w n :=
  mul_nonneg (Real.rpow_nonneg (decreasingRearrangement_nonneg n) _) (hw n)

private lemma abs_le_dR_zero {f : ℕ → ℝ} (hf : BddAbove (Set.range fun i ↦ |f i|)) (i : ℕ) :
    |f i| ≤ decreasingRearrangement (fun j ↦ |f j|) 0 :=
  le_decreasingRearrangement hf (s := {i}) (Finset.card_singleton i) fun _ hj ↦
    (Finset.mem_singleton.mp hj).symm ▸ le_rfl

/-- Decreasing rearrangement vanishes at index `k ≥ s.card` when `r` is supported on `s`. -/
theorem dR_eq_zero_of_subset {r : ℕ → ℝ} (_hr : BddAbove (Set.range r)) {s : Finset ℕ}
    (hs : ∀ i ∉ s, r i = 0) {k : ℕ} (hk : s.card ≤ k) : decreasingRearrangement r k = 0 :=
  le_antisymm (decreasingRearrangement_le_of_card_le le_rfl hk fun i hi ↦ (hs i hi).le)
    (decreasingRearrangement_nonneg k)

private lemma tendsto_sum_max_sub_rpow {a w : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {p : ℝ} (hp : 0 < p)
    (N : ℕ) :
    Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.range N, (max 0 (a k - t)) ^ p * w k) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ k ∈ Finset.range N, (a k) ^ p * w k)) := tendsto_sum_finset _ fun k _ ↦ by
  simpa [max_eq_right (ha k)] using (((tendsto_const_nhds (x := (0 : ℝ))).max
    (((tendsto_const_nhds (x := a k)).sub (continuous_id.tendsto 0)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))).rpow_const (.inr hp.le)).mul_const (w k)

/-- Monotonicity of decreasing rearrangement under pointwise inequality. -/
theorem decreasingRearrangement_mono {r₁ r₂ : ℕ → ℝ} (hr₂ : BddAbove (Set.range r₂))
    (hle : ∀ i, r₁ i ≤ r₂ i) (n : ℕ) :
    decreasingRearrangement r₁ n ≤ decreasingRearrangement r₂ n := by
  rw [decreasingRearrangement_def]; refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
  rintro a (rfl | ⟨s, hs, ha⟩)
  exacts [decreasingRearrangement_nonneg n,
    le_decreasingRearrangement hr₂ hs fun i hi ↦ (ha i hi).trans (hle i)]

/-- Pointwise convergence implies eventual lower bound on decreasing rearrangements. -/
theorem eventually_le_dR_of_tendsto {u : ℕ → ℕ → ℝ} {z : ℕ → ℝ}
    (hu : ∀ m, BddAbove (Set.range fun i ↦ |u m i|)) (hz : BddAbove (Set.range fun i ↦ |z i|))
    (hpt : ∀ i, Tendsto (fun m ↦ u m i) atTop (𝓝 (z i))) (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < decreasingRearrangement (fun i ↦ |z i|) n) :
    ∀ᶠ m in atTop, t ≤ decreasingRearrangement (fun i ↦ |u m i|) n := by
  obtain ⟨s, hs, hsa⟩ := (lt_decreasingRearrangement_iff hz ht0 n).mp ht
  exact ((Filter.eventually_all_finset s).mpr fun i hi ↦
    ((continuous_abs.tendsto (z i)).comp (hpt i)).eventually (Ioi_mem_nhds (hsa i hi))).mono
    fun m hm ↦ le_decreasingRearrangement (hu m) hs fun i hi ↦ (hm i hi).le

private lemma decreasingRearrangement_smul (c : ℝ) {f : ℕ → ℝ}
    (hf : BddAbove (Set.range fun i ↦ |f i|)) (n : ℕ) :
    decreasingRearrangement (fun i ↦ |(c • f) i|) n =
      |c| * decreasingRearrangement (fun i ↦ |f i|) n := by
  have hle (d : ℝ) {g : ℕ → ℝ} (hg : BddAbove (Set.range fun i ↦ |g i|)) (hd : d ≠ 0) :
      decreasingRearrangement (fun i ↦ |(d • g) i|) n ≤
        |d| * decreasingRearrangement (fun i ↦ |g i|) n := by
    have hp := abs_pos.mpr hd; rw [decreasingRearrangement_def]
    refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_; rintro a (rfl | ⟨s, hs, ha⟩)
    exacts [mul_nonneg hp.le (decreasingRearrangement_nonneg n), (div_le_iff₀' hp).mp <|
      le_decreasingRearrangement hg hs fun i hi ↦
        (div_le_iff₀' hp).mpr (by simpa [abs_mul] using ha i hi)]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [show (fun i : ℕ ↦ |((0 : ℝ) • f) i|) = 0 from funext fun _ ↦ by simp,
      decreasingRearrangement_zero]; simp
  · obtain ⟨M, hM⟩ := hf
    have hbdd : BddAbove (Set.range fun i ↦ |(c • f) i|) := ⟨|c| * M, fun _ ⟨i, hi⟩ ↦ hi ▸ by
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (hM ⟨i, rfl⟩) (abs_nonneg c)⟩
    have hinv := hle c⁻¹ hbdd (inv_ne_zero hc)
    rw [show (fun i ↦ |(c⁻¹ • (c • f)) i|) = (fun i ↦ |f i|) from by ext i; simp [hc],
      abs_inv] at hinv
    exact le_antisymm (hle c ⟨M, hM⟩ hc)
      ((le_inv_mul_iff₀ (abs_pos.mpr hc)).mp (by simpa [mul_comm] using hinv))

private lemma sum_rpow_le_sum_dR {r : ℕ → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr : BddAbove (Set.range r))
    {p : ℝ} (hp : 0 < p) (s : Finset ℕ) :
    ∑ i ∈ s, (r i) ^ p ≤ ∑ n ∈ Finset.range s.card, (decreasingRearrangement r n) ^ p := by
  classical
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let σ := Tuple.sortDesc (fun k : Fin s.card ↦ r (e k))
  let g := σ.toEmbedding.trans (e.toEmbedding.trans (Function.Embedding.subtype _))
  calc ∑ i ∈ s, (r i) ^ p = ∑ k : Fin s.card, (r (g k)) ^ p := by
        rw [← Finset.sum_coe_sort s, ← e.sum_comp, ← Equiv.sum_comp σ]; rfl
    _ ≤ ∑ k : Fin s.card, (decreasingRearrangement r k) ^ p := Finset.sum_le_sum fun k _ ↦
        Real.rpow_le_rpow (hr0 _) (le_decreasingRearrangement hr (s := (Finset.Iic k).map g)
          (by simp) fun i hi ↦ let ⟨j, _, hj⟩ := Finset.mem_map.mp hi
            hj ▸ Tuple.antitone_sortDesc (fun k : Fin s.card ↦ r (e k))
              (Finset.mem_Iic.mp ‹_›)) hp.le
    _ = _ := Fin.sum_univ_eq_sum_range (fun n ↦ (decreasingRearrangement r n) ^ p) _

private lemma sum_dR_rpow_le {r : ℕ → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr : BddAbove (Set.range r))
    {p : ℝ} (hp : 0 < p) (k : ℕ) {C : ℝ}
    (hC : ∀ t : Finset ℕ, t.card = k + 1 → ∑ i ∈ t, r i ^ p ≤ C) :
    ∑ n ∈ Finset.range (k + 1), (decreasingRearrangement r n) ^ p ≤ C := by
  classical
  have ht := tendsto_sum_max_sub_rpow (a := decreasingRearrangement r) (w := fun _ ↦ 1)
    decreasingRearrangement_nonneg hp (k + 1)
  refine le_of_tendsto (by simpa using ht) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hex (m : ℕ) : ∃ t : Finset ℕ, t.card = m ∧ ∑ n ∈ Finset.range m,
      (max 0 (decreasingRearrangement r n - ε)) ^ p ≤ ∑ i ∈ t, (r i) ^ p := by
    induction m with
    | zero => exact ⟨∅, rfl, by simp⟩
    | succ m ih =>
      obtain ⟨t, ht, hsum⟩ := ih
      obtain ⟨i, hit, hi_le⟩ : ∃ i ∉ t,
          (max 0 (decreasingRearrangement r m - ε)) ^ p ≤ (r i) ^ p := by
        by_cases hlt : ε < decreasingRearrangement r m
        · obtain ⟨s, _, hsa⟩ :=
            (lt_decreasingRearrangement_iff hr (sub_nonneg.mpr hlt.le) m).mp (sub_lt_self _ hε)
          obtain ⟨i, his, hit⟩ :=
            Finset.exists_mem_notMem_of_card_lt_card (by omega : t.card < s.card)
          exact ⟨i, hit, Real.rpow_le_rpow (le_max_left _ _)
            (max_le (hr0 i) (hsa i his).le) hp.le⟩
        · obtain ⟨i, hit⟩ := Infinite.exists_notMem_finset t
          exact ⟨i, hit, by rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hlt)),
            Real.zero_rpow hp.ne']; exact Real.rpow_nonneg (hr0 i) p⟩
      exact ⟨insert i t, (Finset.card_insert_of_notMem hit).trans (by rw [ht]), by
        rw [Finset.sum_range_succ, Finset.sum_insert hit, add_comm (r i ^ p)]
        exact add_le_add hsum hi_le⟩
  obtain ⟨t, ht, hsum⟩ := hex (k + 1); exact hsum.trans (hC t ht)

private lemma lorentz_abel_ennreal {w : ℕ → ℝ} (hw_anti : Antitone w)
    (hw_lim : Tendsto w atTop (𝓝 0)) {r : ℕ → ℝ} (_hr : BddAbove (Set.range r)) {p : ℝ} :
    ∑' n : ℕ, ENNReal.ofReal ((decreasingRearrangement r n) ^ p * w n) =
      ∑' k : ℕ, ENNReal.ofReal ((w k - w (k + 1)) *
        ∑ n ∈ Finset.range (k + 1), (decreasingRearrangement r n) ^ p) := by
  have hw_tsum (n : ℕ) : ENNReal.ofReal (w n) =
      ∑' k : ℕ, if n ≤ k then ENNReal.ofReal (w k - w (k + 1)) else 0 := by
    have hpart (m : ℕ) : ∑ k ∈ Finset.range m, ENNReal.ofReal (w (k + n) - w (k + 1 + n)) =
        ENNReal.ofReal (w n - w (m + n)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ sub_nonneg.mpr (hw_anti (by omega)),
        Finset.sum_range_sub' (fun k ↦ w (k + n)) m, zero_add]
    have hlim : Tendsto (fun m ↦ ENNReal.ofReal (w n - w (m + n))) atTop
        (𝓝 (ENNReal.ofReal (w n))) := by
      simpa [Function.comp_def, sub_zero] using (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds (x := w n)).sub (hw_lim.comp (tendsto_add_atTop_nat n)))
    have h0 := HasSum.tsum_eq ((ENNReal.hasSum_iff_tendsto_nat _).mpr
      (hlim.congr fun m ↦ (hpart m).symm))
    have h1 := (add_left_injective n).tsum_eq
      (f := fun k ↦ if n ≤ k then ENNReal.ofReal (w k - w (k + 1)) else 0) fun k hk ↦
        if h : n ≤ k then ⟨k - n, Nat.sub_add_cancel h⟩ else absurd (by simp [h]) hk
    rw [← h0, ← h1]; exact tsum_congr fun m ↦ by simp [add_right_comm]
  calc ∑' n, ENNReal.ofReal ((decreasingRearrangement r n) ^ p * w n)
      = ∑' n, ∑' k, if n ≤ k then ENNReal.ofReal ((decreasingRearrangement r n) ^ p) *
          ENNReal.ofReal (w k - w (k + 1)) else 0 := tsum_congr fun n ↦ by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (decreasingRearrangement_nonneg n) _),
          hw_tsum n, ← ENNReal.tsum_mul_left]; exact tsum_congr fun k ↦ by split_ifs <;> simp
    _ = ∑' k, ∑' n, if n ≤ k then ENNReal.ofReal ((decreasingRearrangement r n) ^ p) *
          ENNReal.ofReal (w k - w (k + 1)) else 0 := tsum_comm
    _ = _ := tsum_congr fun k ↦ by
        rw [tsum_eq_sum (s := Finset.range (k + 1)) fun n hn ↦ by
            simp [show ¬ n ≤ k by simp only [Finset.mem_range, not_lt] at hn; omega],
          Finset.sum_congr rfl (fun n hn ↦ ite_eq_left_iff.mpr fun h ↦
            absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) h), ← Finset.sum_mul,
          ← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ Real.rpow_nonneg
            (decreasingRearrangement_nonneg n) _),
          ← ENNReal.ofReal_mul (Finset.sum_nonneg fun n _ ↦ Real.rpow_nonneg
            (decreasingRearrangement_nonneg n) _), mul_comm]

private lemma lorentz_from_abel {u v : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n) (hv0 : ∀ k, 0 ≤ v k)
    (heq : ∑' n, ENNReal.ofReal (u n) = ∑' k, ENNReal.ofReal (v k)) (hu : Summable u) :
    Summable v ∧ ∑' n, u n = ∑' k, v k := by
  have hfin : ∑' k, ENNReal.ofReal (v k) = ENNReal.ofReal (∑' n, u n) :=
    heq.symm.trans (ENNReal.ofReal_tsum_of_nonneg hu0 hu).symm
  have hv : Summable v := summable_of_sum_le (c := ∑' n, u n) hv0 fun s ↦ by
    rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hu0),
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hv0 k, ← hfin]
    exact CompleteLattice.summable.sum_le_tsum s fun _ _ ↦ zero_le
  have hEq := hfin.symm.trans (ENNReal.ofReal_tsum_of_nonneg hv0 hv).symm
  exact ⟨hv, le_antisymm ((ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hv0)).mp hEq.le)
    ((ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hu0)).mp hEq.symm.le)⟩

/-- Triangle inequality and addition closure for `MemLorentz`. -/
theorem lorentz_add_helper {w : ℕ → ℝ} (hw : Antitone w ∧ (∀ n, 0 ≤ w n) ∧ w 0 = 1 ∧
    Tendsto w atTop (𝓝 0)) {p : ℝ} (hp : 1 ≤ p) {f g : ℕ → ℝ} (hf : MemLorentz w p f)
    (hg : MemLorentz w p g) :
    MemLorentz w p (f + g) ∧
      (∑' n, (decreasingRearrangement (fun i ↦ |(f + g) i|) n) ^ p * w n) ^ (1 / p) ≤
        (∑' n, (decreasingRearrangement (fun i ↦ |f i|) n) ^ p * w n) ^ (1 / p) +
          (∑' n, (decreasingRearrangement (fun i ↦ |g i|) n) ^ p * w n) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans_le hp; obtain ⟨Mf, hMf⟩ := hf.1; obtain ⟨Mg, hMg⟩ := hg.1
  have hfg_bdd : BddAbove (Set.range fun i ↦ |(f + g) i|) := ⟨Mf + Mg, fun _ ⟨i, hi⟩ ↦
    hi ▸ (abs_add_le _ _).trans (add_le_add (hMf ⟨i, rfl⟩) (hMg ⟨i, rfl⟩))⟩
  let dR : (ℕ → ℝ) → ℕ → ℝ := decreasingRearrangement; let Δ (k : ℕ) := w k - w (k + 1)
  have hΔ (k) : 0 ≤ Δ k := sub_nonneg.mpr (hw.1 k.le_succ)
  let Rf := dR (fun i ↦ |f i|); let Rg := dR (fun i ↦ |g i|); let Rfg := dR (fun i ↦ |(f + g) i|)
  let term (R : ℕ → ℝ) (k : ℕ) :=
    (Δ k) ^ (1 / p) * (∑ n ∈ Finset.range (k + 1), R n ^ p) ^ (1 / p)
  have hsum_nn {R : ℕ → ℝ} (hR : ∀ n, 0 ≤ R n) (k) : 0 ≤ ∑ n ∈ Finset.range (k + 1), R n ^ p :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hR _) _
  have hterm_nn {R : ℕ → ℝ} (hR : ∀ n, 0 ≤ R n) (k) : 0 ≤ term R k :=
    mul_nonneg (Real.rpow_nonneg (hΔ k) _) (Real.rpow_nonneg (hsum_nn hR k) _)
  have hterm_pow {R : ℕ → ℝ} (hR : ∀ n, 0 ≤ R n) (k) :
      term R k ^ p = Δ k * ∑ n ∈ Finset.range (k + 1), R n ^ p := by
    rw [Real.mul_rpow (Real.rpow_nonneg (hΔ k) _) (Real.rpow_nonneg (hsum_nn hR k) _),
      ← Real.rpow_mul (hΔ k), ← Real.rpow_mul (hsum_nn hR k), one_div_mul_cancel hp0.ne',
      Real.rpow_one, Real.rpow_one]
  have h_ab {h : ℕ → ℝ} (hh : MemLorentz w p h) :=
    let hR : ∀ n, 0 ≤ dR (fun i ↦ |h i|) n := decreasingRearrangement_nonneg
    lorentz_from_abel (lorentz_term_nn hw.2.1 hh.1) (fun k ↦ Real.rpow_nonneg (hterm_nn hR k) p)
      ((lorentz_abel_ennreal (p := p) hw.1 hw.2.2.2 hh.1).trans
        (tsum_congr fun k ↦ congrArg ENNReal.ofReal (hterm_pow hR k).symm)) hh.2
  obtain ⟨hAsum, hAeq⟩ := h_ab hf; obtain ⟨hBsum, hBeq⟩ := h_ab hg
  have hRf_nn : ∀ n, 0 ≤ Rf n := decreasingRearrangement_nonneg
  have hRg_nn : ∀ n, 0 ≤ Rg n := decreasingRearrangement_nonneg
  have hRfg_nn : ∀ n, 0 ≤ Rfg n := decreasingRearrangement_nonneg
  have hC_le (k : ℕ) : term Rfg k ≤ term Rf k + term Rg k := by
    dsimp only [term]; rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hΔ k) _)
    have hpow : ∑ n ∈ Finset.range (k + 1), Rfg n ^ p ≤
        ((∑ n ∈ Finset.range (k + 1), Rf n ^ p) ^ (1 / p) +
          (∑ n ∈ Finset.range (k + 1), Rg n ^ p) ^ (1 / p)) ^ p :=
      sum_dR_rpow_le (fun _ ↦ abs_nonneg _) hfg_bdd hp0 k fun s hs ↦ by
        have hsum0 : 0 ≤ ∑ i ∈ s, |f i + g i| ^ p := Finset.sum_nonneg fun _ _ ↦ by positivity
        have hbd {h : ℕ → ℝ} (hh : BddAbove (Set.range fun i ↦ |h i|)) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ by positivity)
          ((sum_rpow_le_sum_dR (fun _ ↦ abs_nonneg _) hh hp0 s).trans_eq (by rw [hs]))
          (by positivity : (0 : ℝ) ≤ 1 / p)
        have hpow0 := Real.rpow_le_rpow (Real.rpow_nonneg hsum0 (1 / p))
          ((Real.Lp_add_le s f g hp).trans (add_le_add (hbd hf.1) (hbd hg.1))) hp0.le
        rwa [← Real.rpow_mul hsum0, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow0
    have hadd_nn := add_nonneg (Real.rpow_nonneg (hsum_nn hRf_nn k) (1 / p))
      (Real.rpow_nonneg (hsum_nn hRg_nn k) (1 / p))
    exact (Real.rpow_le_rpow (hsum_nn hRfg_nn k) hpow (by positivity)).trans_eq (by
      rw [← Real.rpow_mul hadd_nn, mul_one_div_cancel hp0.ne', Real.rpow_one])
  have hmink := Real.Lp_add_le_tsum_of_nonneg hp (hterm_nn hRf_nn) (hterm_nn hRg_nn) hAsum hBsum
  have hCsum := Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (hterm_nn hRfg_nn k) _)
    (fun k ↦ Real.rpow_le_rpow (hterm_nn hRfg_nn k) (hC_le k) hp0.le) hmink.1
  obtain ⟨hfg_sum, hfg_eq⟩ := lorentz_from_abel (fun k ↦ mul_nonneg (hΔ k) (hsum_nn hRfg_nn k))
    (lorentz_term_nn hw.2.1 hfg_bdd) (lorentz_abel_ennreal hw.1 hw.2.2.2 hfg_bdd).symm
    (hCsum.congr fun k ↦ hterm_pow hRfg_nn k)
  refine ⟨⟨hfg_bdd, hfg_sum⟩, ?_⟩
  change (∑' n, Rfg n ^ p * w n) ^ (1 / p) ≤
    (∑' n, Rf n ^ p * w n) ^ (1 / p) + (∑' n, Rg n ^ p * w n) ^ (1 / p)
  rw [hfg_eq.symm.trans (tsum_congr fun k ↦ (hterm_pow hRfg_nn k).symm), hAeq, hBeq]
  exact (Real.rpow_le_rpow (tsum_nonneg fun k ↦ Real.rpow_nonneg (hterm_nn hRfg_nn k) _)
    (hCsum.tsum_le_tsum (fun k ↦ Real.rpow_le_rpow (hterm_nn hRfg_nn k) (hC_le k) hp0.le)
      hmink.1) (one_div_nonneg.mpr hp0.le)).trans hmink.2

end LorentzHelpers

/-- Lorentz sequence space `d(w, p)` (`main.tex` lines 768--778) over `ℕ` (`1 ≤ p < ∞`). -/
@[ext] structure LorentzSeqSpace (w : ℕ → ℝ) (hw : Antitone w ∧ (∀ n, 0 ≤ w n) ∧ w 0 = 1 ∧
    Tendsto w atTop (𝓝 0)) (p : ℝ) (hp : 1 ≤ p) where
  /-- Underlying scalar sequence. -/
  toFun : ℕ → ℝ
  /-- Membership condition `MemLorentz w p toFun`. -/
  mem' : MemLorentz w p toFun

section LorentzCore
open LorentzSeqSpace (ext)
open TauCeti (decreasingRearrangement decreasingRearrangement_nonneg
  le_decreasingRearrangement decreasingRearrangement_le_of_card_le decreasingRearrangement_zero)
variable {w : ℕ → ℝ} {hw : Antitone w ∧ (∀ n, 0 ≤ w n) ∧ w 0 = 1 ∧ Tendsto w atTop (𝓝 0)}
  {p : ℝ} {hp : 1 ≤ p}

instance LorentzSeqSpace.instCoeFun : CoeFun (LorentzSeqSpace w hw p hp) (fun _ ↦ ℕ → ℝ) :=
  ⟨(·.toFun)⟩
@[simp] theorem LorentzSeqSpace.mk_apply (f : ℕ → ℝ) (hf : MemLorentz w p f) (n : ℕ) :
    (⟨f, hf⟩ : LorentzSeqSpace w hw p hp) n = f n := rfl

include hp in
theorem memLorentz_zero : MemLorentz w p 0 :=
  ⟨⟨0, by rintro _ ⟨_, rfl⟩; simp⟩, by
    rw [show (fun i : ℕ ↦ |(0 : ℕ → ℝ) i|) = 0 from funext fun _ ↦ abs_zero]
    simp [decreasingRearrangement_zero, (zero_lt_one.trans_le hp).ne']⟩

theorem memLorentz_mono (hw_nn : ∀ n, 0 ≤ w n) (hp' : 1 ≤ p) {f g : ℕ → ℝ}
    (hf : MemLorentz w p f) (hfg : ∀ i, |g i| ≤ |f i|) : MemLorentz w p g :=
  let ⟨M, hM⟩ := hf.1
  let hb : BddAbove (Set.range fun i ↦ |g i|) :=
    ⟨M, fun _ ⟨i, hi⟩ ↦ hi ▸ (hfg i).trans (hM ⟨i, rfl⟩)⟩
  ⟨hb, Summable.of_nonneg_of_le (lorentz_term_nn hw_nn hb) (fun n ↦ mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (decreasingRearrangement_nonneg n)
      (decreasingRearrangement_mono hf.1 hfg n) (zero_le_one.trans hp')) (hw_nn n)) hf.2⟩

theorem memLorentz_smul (c : ℝ) {f : ℕ → ℝ} (hf : MemLorentz w p f) : MemLorentz w p (c • f) :=
  let ⟨M, hM⟩ := hf.1
  ⟨⟨|c| * M, fun _ ⟨i, hi⟩ ↦ hi ▸ by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hM ⟨i, rfl⟩) (abs_nonneg c)⟩,
   (hf.2.mul_left (|c| ^ p)).congr fun n ↦ by rw [decreasingRearrangement_smul c hf.1 n,
     Real.mul_rpow (abs_nonneg _) (decreasingRearrangement_nonneg n), mul_assoc]⟩

instance LorentzSeqSpace.instAddCommGroup : AddCommGroup (LorentzSeqSpace w hw p hp) where
  zero := ⟨0, memLorentz_zero (w := w) (p := p) (hp := hp)⟩
  neg x := ⟨-x.toFun, memLorentz_mono hw.2.1 hp x.2 fun _ ↦ by simp⟩
  add x y := ⟨x.toFun + y.toFun, (lorentz_add_helper hw hp x.2 y.2).1⟩
  sub x y := ⟨x.toFun - y.toFun, sub_eq_add_neg x.toFun y.toFun ▸
    (lorentz_add_helper hw hp x.2 (memLorentz_mono hw.2.1 hp y.2 fun _ ↦ by simp)).1⟩
  nsmul n x := ⟨n • x.toFun, Nat.cast_smul_eq_nsmul ℝ n x.toFun ▸ memLorentz_smul (n : ℝ) x.2⟩
  zsmul n x := ⟨n • x.toFun, Int.cast_smul_eq_zsmul ℝ n x.toFun ▸ memLorentz_smul (n : ℝ) x.2⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _); add_comm _ _ := ext (add_comm _ _)
  zero_add _ := ext (zero_add _); add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _); sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _); nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _); zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)

instance LorentzSeqSpace.instModule : Module ℝ (LorentzSeqSpace w hw p hp) where
  smul c x := ⟨c • x.toFun, memLorentz_smul c x.2⟩
  one_smul _ := ext (one_smul ℝ _); mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _); zero_smul _ := ext (zero_smul ℝ _)
  smul_add _ _ _ := ext (smul_add _ _ _); add_smul _ _ _ := ext (add_smul _ _ _)

/-- Norm function on the Lorentz sequence space `LorentzSeqSpace w hw p hp`. -/
def lorentzNormFn (x : LorentzSeqSpace w hw p hp) : ℝ :=
  (∑' n, (TauCeti.decreasingRearrangement (fun i ↦ |x i|) n) ^ p * w n) ^ (1 / p)

instance LorentzSeqSpace.instNorm : Norm (LorentzSeqSpace w hw p hp) := ⟨lorentzNormFn⟩

theorem LorentzSeqSpace.normedSpaceCore : NormedSpace.Core ℝ (LorentzSeqSpace w hw p hp) where
  norm_nonneg x := Real.rpow_nonneg (tsum_nonneg (lorentz_term_nn hw.2.1 x.2.1)) _
  norm_smul c x := by
    have hp0 := zero_lt_one.trans_le hp; rw [Real.norm_eq_abs]
    change (∑' n, (decreasingRearrangement (fun i ↦ |(c • x.toFun) i|) n) ^ p * w n) ^ (1 / p) =
      |c| * lorentzNormFn x
    have hsum : (∑' n, (decreasingRearrangement (fun i ↦ |(c • x.toFun) i|) n) ^ p * w n) =
        |c| ^ p * ∑' n, (decreasingRearrangement (fun i ↦ |x.toFun i|) n) ^ p * w n := by
      rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by
        rw [decreasingRearrangement_smul c x.2.1 n, Real.mul_rpow (abs_nonneg _)
          (decreasingRearrangement_nonneg n), mul_assoc]
    rw [hsum, Real.mul_rpow (by positivity) (tsum_nonneg (lorentz_term_nn hw.2.1 x.2.1)),
      ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]; rfl
  norm_triangle x y := (lorentz_add_helper hw hp x.2 y.2).2
  norm_eq_zero_iff x := by
    have hp0 := zero_lt_one.trans_le hp; change lorentzNormFn x = 0 ↔ x = 0
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by
      subst h0; change (∑' n, (decreasingRearrangement (fun i ↦ |toFun 0 i|) n) ^ p * w n) ^ _ = 0
      rw [show (fun i : ℕ ↦ |toFun 0 i|) = 0 from funext fun _ ↦ abs_zero]
      simp_rw [decreasingRearrangement_zero]; simp [hp0.ne']⟩
    have h0_term : (decreasingRearrangement (fun i ↦ |x.toFun i|) 0) ^ p * w 0 = 0 :=
      le_antisymm (((Real.rpow_eq_zero (tsum_nonneg (lorentz_term_nn hw.2.1 x.2.1))
        (one_div_ne_zero hp0.ne')).mp h0) ▸ x.2.2.le_tsum 0 fun _ _ ↦
        lorentz_term_nn hw.2.1 x.2.1 _) (lorentz_term_nn hw.2.1 x.2.1 0)
    rw [hw.2.2.1, mul_one, Real.rpow_eq_zero (decreasingRearrangement_nonneg 0)
      hp0.ne'] at h0_term
    ext i; exact abs_eq_zero.mp <| le_antisymm ((abs_le_dR_zero x.2.1 i).trans_eq h0_term)
      (abs_nonneg _)

instance LorentzSeqSpace.instNormedAddCommGroup :
    NormedAddCommGroup (LorentzSeqSpace w hw p hp) := .ofCore LorentzSeqSpace.normedSpaceCore
instance LorentzSeqSpace.instNormedSpace : NormedSpace ℝ (LorentzSeqSpace w hw p hp) :=
  .ofCore LorentzSeqSpace.normedSpaceCore

theorem LorentzSeqSpace.norm_rpow_eq_tsum (x : LorentzSeqSpace w hw p hp) :
    ‖x‖ ^ p = ∑' n, (TauCeti.decreasingRearrangement (fun i ↦ |x i|) n) ^ p * w n := by
  have hp0 := zero_lt_one.trans_le hp
  change ((∑' n, (decreasingRearrangement (fun i ↦ |x i|) n) ^ p * w n) ^ (1 / p)) ^ p = _
  rw [one_div]; exact Real.rpow_inv_rpow (tsum_nonneg (lorentz_term_nn hw.2.1 x.2.1)) hp0.ne'

private lemma lorentz_abs_le_norm (x : LorentzSeqSpace w hw p hp) (i : ℕ) : |x i| ≤ ‖x‖ := by
  have hp0 := zero_lt_one.trans_le hp
  refine (Real.rpow_le_rpow_iff (abs_nonneg _) (norm_nonneg _) hp0).mp ?_
  calc |x i| ^ p ≤ (decreasingRearrangement (fun j ↦ |x j|) 0) ^ p * w 0 := by
        rw [hw.2.2.1, mul_one]
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_le_dR_zero x.2.1 i) hp0.le
    _ ≤ ‖x‖ ^ p := (LorentzSeqSpace.norm_rpow_eq_tsum x).symm ▸
        x.2.2.le_tsum 0 fun _ _ ↦ lorentz_term_nn hw.2.1 x.2.1 _

include hw hp in
private lemma memLorentz_of_tendsto_coord {u : ℕ → ℕ → ℝ} {z : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hu_mem : ∀ k, MemLorentz w p (u k))
    (hu_bd : ∀ k, (∑' n, (decreasingRearrangement (fun i ↦ |u k i|) n) ^ p * w n) ≤ C ^ p)
    (hpt : ∀ i, Tendsto (fun k ↦ u k i) atTop (𝓝 (z i))) :
    MemLorentz w p z ∧
      (∑' n, (decreasingRearrangement (fun i ↦ |z i|) n) ^ p * w n) ≤ C ^ p := by
  have hp0 := zero_lt_one.trans_le hp
  have hz_bdd : BddAbove (Set.range fun i ↦ |z i|) := ⟨C, fun _ ⟨i, hi⟩ ↦ hi ▸ le_of_tendsto
    ((continuous_abs.tendsto _).comp (hpt i)) (Eventually.of_forall fun k ↦
      (Real.rpow_le_rpow_iff (abs_nonneg _) hC hp0).mp <|
        ((Real.rpow_le_rpow (abs_nonneg _) (abs_le_dR_zero (hu_mem k).1 i) hp0.le).trans_eq
          (by rw [hw.2.2.1, mul_one])).trans (((hu_mem k).2.le_tsum 0 fun _ _ ↦
            lorentz_term_nn hw.2.1 (hu_mem k).1 _).trans (hu_bd k)))⟩
  refine let hst := summable_tsum_of_bdd (lorentz_term_nn hw.2.1 hz_bdd) fun N ↦ ?_;
    ⟨⟨hz_bdd, hst.1⟩, hst.2⟩
  refine le_of_tendsto (tendsto_sum_max_sub_rpow (a := decreasingRearrangement (fun i ↦ |z i|))
    (w := w) decreasingRearrangement_nonneg hp0 N) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hterm (n : ℕ) : ∀ᶠ k in atTop, max 0 (decreasingRearrangement (fun i ↦ |z i|) n - ε) ≤
      decreasingRearrangement (fun i ↦ |u k i|) n := by
    by_cases hlt : ε < decreasingRearrangement (fun i ↦ |z i|) n
    · exact (eventually_le_dR_of_tendsto (fun k ↦ (hu_mem k).1) hz_bdd hpt n
        (sub_nonneg.mpr hlt.le) (sub_lt_self _ hε)).mono fun k hk ↦ by
          rwa [max_eq_right (sub_nonneg.mpr hlt.le)]
    · exact Eventually.of_forall fun k ↦ by
        rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hlt))]
        exact decreasingRearrangement_nonneg n
  obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset (Finset.range N)).mpr fun n _ ↦ hterm n).exists
  exact (Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (le_max_left _ _) (hk n hn) hp0.le) (hw.2.1 n)).trans
    (((hu_mem k).2.sum_le_tsum _ fun _ _ ↦ lorentz_term_nn hw.2.1 (hu_mem k).1 _).trans (hu_bd k))

instance LorentzSeqSpace.instCompleteSpace : CompleteSpace (LorentzSeqSpace w hw p hp) :=
  completeSpace_of_seq (·.toFun) (fun _ _ h ↦ ext (funext h)) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun k ↦ ⟨1, one_pos, fun x ↦ (lorentz_abs_le_norm x k).trans_eq (one_mul _).symm⟩)
    fun u z hu hz {ε} hε ↦ by
      have hp0 := zero_lt_one.trans_le hp; obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      refine ⟨N, fun n hn ↦ ?_⟩
      obtain ⟨hmem, hle⟩ := memLorentz_of_tendsto_coord (hw := hw) (hp := hp) hε.le
        (fun m ↦ (u (m + N) - u n).2)
        (fun m ↦ (LorentzSeqSpace.norm_rpow_eq_tsum _).symm ▸ Real.rpow_le_rpow (norm_nonneg _)
          (by simpa [dist_eq_norm] using (hN (m + N) (Nat.le_add_left N m) n hn).le) hp0.le)
        fun i ↦ ((hz i).comp (tendsto_add_atTop_nat N)).sub_const _
      exact ⟨⟨z - (u n).toFun, hmem⟩, fun _ ↦ rfl, (Real.rpow_le_rpow_iff (norm_nonneg _)
        hε.le hp0).mp ((LorentzSeqSpace.norm_rpow_eq_tsum _).symm ▸ hle)⟩

instance LorentzSeqSpace.instIsBanachSequenceSpace :
    IsBanachSequenceSpace ℕ (LorentzSeqSpace w hw p hp) where
  ext _ _ h := ext (funext h); coe_add _ _ _ := rfl; coe_smul c x γ := smul_eq_mul c (x.toFun γ)
  mem_finsetIndicator S :=
    have hp0 := zero_lt_one.trans_le hp
    have hbdd : BddAbove (Set.range fun i ↦ |(S : Set ℕ).indicator (1 : ℕ → ℝ) i|) :=
      ⟨1, by rintro _ ⟨i, rfl⟩; by_cases hi : i ∈ S <;> simp [hi]⟩
    ⟨⟨(S : Set ℕ).indicator 1, hbdd, summable_of_ne_finset_zero (s := Finset.range S.card)
      fun n hn ↦ by
        rw [dR_eq_zero_of_subset hbdd (fun i hi ↦ by
          rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hi), abs_zero])
          (by simpa using hn), Real.zero_rpow hp0.ne', zero_mul]⟩, fun _ ↦ rfl⟩
  solid x y hy := by
    have hp0 := zero_lt_one.trans_le hp; have hy_mem := memLorentz_mono hw.2.1 hp x.2 hy
    refine ⟨⟨y, hy_mem⟩, fun _ ↦ rfl, (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _)
      hp0).mp ?_⟩
    rw [LorentzSeqSpace.norm_rpow_eq_tsum ⟨y, hy_mem⟩, LorentzSeqSpace.norm_rpow_eq_tsum]
    exact hy_mem.2.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (decreasingRearrangement_nonneg n) (decreasingRearrangement_mono x.2.1 hy n)
      hp0.le) (hw.2.1 n)) x.2.2

end LorentzCore

end Papers.arxiv_2411_09430
