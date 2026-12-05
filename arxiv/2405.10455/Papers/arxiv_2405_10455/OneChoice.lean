module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Calvillo, Luc Devroye, Gábor
   Lugosi, "Subtractive random forests with two choices", arXiv:2405.10455,
   https://arxiv.org/abs/2405.10455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10455.ProbDefs

import TauCeti.Probability.Ergodic.BernoulliShift
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.Process.PathLaw.Filtration
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# One-choice subtractive random forest theorems and barrier lemmas

Section 2 (`Surf2arXiv.tex:641-675`) plus the `q_1 = 0`-free finite-window barrier lemma used in
Sections 3 and 4.1.

## Main declarations

* `rProb_rec`: renewal recursion `r_n = ∑_{i=1}^n q_i r_{n-i}` for `n ≥ 1`.
* `windowBarrierTime`: measurable first shift time yielding a `K`-window barrier along a path.
* `exists_windowBarrierTime_of_integrable`, `exists_window_barrier_of_integrable`:
  `q_1 = 0`-free finite-window barrier under finite mean.
* `th1_surf`: positive a.s. finite vertex `N` reached by all `n ≥ N` (`E Z < ∞`, `q_1 > 0`).
* `corollary_surf`: two-choice shortest-edge chain `S_n` specialization of `th1_surf`.
* `th2_surf`: when `E Z = ∞` and `q_i > 0` for all `i ≥ 1`, every tree in the one-choice forest
  is almost surely finite.

## Source correspondence

* Section 1.1 (`Surf2arXiv.tex:364`): `rProb_rec`.
* Section 2 (`Surf2arXiv.tex:646-675`): `th1_surf`, `corollary_surf`, `th2_surf`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology symmDiff

namespace Papers.arxiv_2405_10455

/-! ### Renewal recursion -/

/-- Renewal recursion for the one-choice hitting probability (`Surf2arXiv.tex:364`):
`r_n = ∑_{i=1}^n q_i r_{n-i}` for `n ≥ 1`. -/
lemma rProb_rec (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    rProb μ n = ∑ i ∈ Finset.Icc 1 n, qProb μ i * rProb μ (n - i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact rProb_succ μ h0 m

/-! ### Deterministic chain-shift helpers -/

private lemma zChain_add_of_ones {z : ℕ → ℕ} {M K d : ℕ}
    (hones : ∀ k ∈ Finset.Ico 1 K, z (M + k) = 1) (hd : d < K) :
    (M : ℤ) ∈ zChain z (M + d : ℕ) := by
  induction d with
  | zero => simp
  | succ r ih =>
    have hz1 : z (M + (r + 1)) = 1 := hones (r + 1) (Finset.mem_Ico.2 ⟨by omega, hd⟩)
    have hpos : (1 : ℤ) ≤ ((M + (r + 1) : ℕ) : ℤ) := by omega
    have htoNat : ((M + (r + 1) : ℕ) : ℤ).toNat = M + (r + 1) := Int.toNat_natCast _
    rw [zChain_pos z hpos, htoNat, hz1]
    have hsub : ((M + (r + 1) : ℕ) : ℤ) - max (1 : ℤ) ((1 : ℕ) : ℤ) =
        ((M + r : ℕ) : ℤ) := by omega
    rw [hsub]
    exact Finset.mem_insert_of_mem (ih (by omega))

private lemma mem_zChain_add_of_ones {z : ℕ → ℕ} {i : ℤ} {n N r : ℕ}
    (hn : i ∈ zChain z n) (hones : ∀ k ∈ Finset.Icc (n + 1) (n + N), z k = 1) (hr : r ≤ N) :
    i ∈ zChain z (n + r : ℕ) := by
  induction r with
  | zero => simpa using hn
  | succ k ih =>
    have hz1 : z (n + k + 1) = 1 := hones (n + k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hpos : (1 : ℤ) ≤ ((n + (k + 1) : ℕ) : ℤ) := by omega
    have htoNat : ((n + (k + 1) : ℕ) : ℤ).toNat = n + k + 1 := by omega
    rw [zChain_pos z hpos, htoNat, hz1]
    have hsub : ((n + (k + 1) : ℕ) : ℤ) - max (1 : ℤ) ((1 : ℕ) : ℤ) =
        ((n + k : ℕ) : ℤ) := by omega
    rw [hsub]
    exact Finset.mem_insert_of_mem (ih (by omega))

private lemma mem_zChain_of_mem_zChain_shift {z : ℕ → ℕ} {m j n : ℕ} (hj : 1 ≤ j)
    (hmem : (j : ℤ) ∈ zChain (fun k => z (m + k)) (n - m : ℕ)) :
    (m + j : ℤ) ∈ zChain z n := by
  have hle : (j : ℤ) ≤ ((n - m : ℕ) : ℤ) := le_of_mem_zChain hmem
  have hmj_le : m + j ≤ n := by omega
  have hcast : ((m + j : ℕ) : ℤ) = (m + j : ℤ) := by omega
  rw [← hcast, nat_mem_zChain_iff_zero_mem_shift hmj_le]
  rw [nat_mem_zChain_iff_zero_mem_shift (by omega : j ≤ n - m)] at hmem
  have hsub : n - m - j = n - (m + j) := by omega
  have hfn : (fun k => z (m + (j + k))) = (fun k => z (m + j + k)) := by
    funext k; rw [Nat.add_assoc]
  rwa [hsub, hfn] at hmem

/-! ### Shared infinite-product barrier and ergodic shift machinery -/

private lemma measurableSet_shift_iterate_preimage {S : Set (ℕ → ℕ)} (hS : MeasurableSet S)
    (m : ℕ) : MeasurableSet ((shift ℕ)^[m] ⁻¹' S) :=
  (measurable_shift_iterate m) hS

private def firstShiftHit (S : Set (ℕ → ℕ)) (x : ℕ → ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, 1 ≤ m ∧ (shift ℕ)^[m] x ∈ S then Nat.find h else 1

private lemma one_le_firstShiftHit (S : Set (ℕ → ℕ)) (x : ℕ → ℕ) :
    1 ≤ firstShiftHit S x := by
  classical
  unfold firstShiftHit
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

private lemma shift_iterate_firstShiftHit_mem {S : Set (ℕ → ℕ)} {x : ℕ → ℕ}
    (hx : ∃ m : ℕ, 1 ≤ m ∧ (shift ℕ)^[m] x ∈ S) :
    (shift ℕ)^[firstShiftHit S x] x ∈ S := by
  classical
  unfold firstShiftHit
  rw [dite_eq_left hx]
  exact (Nat.find_spec hx).2

private lemma firstShiftHit_min {S : Set (ℕ → ℕ)} {x : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hx : (shift ℕ)^[m] x ∈ S) : firstShiftHit S x ≤ m := by
  classical
  unfold firstShiftHit
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (shift ℕ)^[k] x ∈ S := ⟨m, hm, hx⟩
  rw [dite_eq_left hex]
  exact Nat.find_min' hex ⟨hm, hx⟩

private lemma firstShiftHit_eq_one_of_not {S : Set (ℕ → ℕ)} {x : ℕ → ℕ}
    (hx : ¬∃ m : ℕ, 1 ≤ m ∧ (shift ℕ)^[m] x ∈ S) : firstShiftHit S x = 1 := by
  classical
  unfold firstShiftHit
  exact dite_eq_right hx

private lemma measurable_firstShiftHit {S : Set (ℕ → ℕ)} (hS : MeasurableSet S) :
    Measurable (firstShiftHit S) := by
  classical
  refine measurable_to_countable' fun n => ?_
  let E : ℕ → Set (ℕ → ℕ) := fun m => (shift ℕ)^[m] ⁻¹' S
  have hE : ∀ m, MeasurableSet (E m) := fun m => measurableSet_shift_iterate_preimage hS m
  rcases eq_or_ne n 0 with rfl | hn0
  · have hpre : firstShiftHit S ⁻¹' {0} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      have := one_le_firstShiftHit S x
      omega
    rw [hpre]
    exact MeasurableSet.empty
  · rcases eq_or_ne n 1 with rfl | hn1
    · have hpre : firstShiftHit S ⁻¹' {1} = E 1 ∪ ⋂ m : ℕ, ⋂ (_ : 1 ≤ m), (E m)ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
          Set.mem_compl_iff, E]
        constructor
        · intro hx
          by_cases hex : ∃ m : ℕ, 1 ≤ m ∧ (shift ℕ)^[m] x ∈ S
          · left
            have hmem := shift_iterate_firstShiftHit_mem hex
            rwa [hx] at hmem
          · right
            intro m hm hxm
            exact hex ⟨m, hm, hxm⟩
        · rintro (hx1 | hnone)
          · exact le_antisymm (firstShiftHit_min le_rfl hx1) (one_le_firstShiftHit S x)
          · exact firstShiftHit_eq_one_of_not fun ⟨m, hm, hxm⟩ => hnone m hm hxm
      rw [hpre]
      exact (hE 1).union (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hE m).compl)
    · have hn2 : 2 ≤ n := by omega
      have hpre : firstShiftHit S ⁻¹' {n} = E n ∩ ⋂ m ∈ Finset.Ico 1 n, (E m)ᶜ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_Ico, Set.mem_compl_iff, E]
        constructor
        · intro hx
          by_cases hex : ∃ m : ℕ, 1 ≤ m ∧ (shift ℕ)^[m] x ∈ S
          · refine ⟨?_, fun m hm hxm => ?_⟩
            · have hmem := shift_iterate_firstShiftHit_mem hex
              rwa [hx] at hmem
            · have hle := firstShiftHit_min hm.1 hxm
              omega
          · have := firstShiftHit_eq_one_of_not hex
            omega
        · rintro ⟨hxn, hlt⟩
          have hex : ∃ m : ℕ, 1 ≤ m ∧ (shift ℕ)^[m] x ∈ S := ⟨n, by omega, hxn⟩
          refine le_antisymm (firstShiftHit_min (by omega) hxn) ?_
          by_contra hlt_find
          exact hlt (firstShiftHit S x) ⟨one_le_firstShiftHit S x, by omega⟩
            (shift_iterate_firstShiftHit_mem hex)
      rw [hpre]
      exact (hE n).inter (MeasurableSet.biInter (Finset.Ico 1 n).countable_toSet
        fun m _ => (hE m).compl)

private def windowBarrierSet (K : ℕ) : Set (ℕ → ℕ) :=
  {x : ℕ → ℕ | ∀ k : ℕ, K ≤ k → 1 ≤ x k ∧ x k ≤ k}

/-- First positive shift time at which a path satisfies the `K`-window barrier condition
`1 ≤ x (m + k) ∧ x (m + k) ≤ k` for all `k ≥ K`. -/
def windowBarrierTime (K : ℕ) (x : ℕ → ℕ) : ℕ :=
  firstShiftHit (windowBarrierSet K) x

lemma one_le_windowBarrierTime (K : ℕ) (x : ℕ → ℕ) : 1 ≤ windowBarrierTime K x :=
  one_le_firstShiftHit (windowBarrierSet K) x

lemma windowBarrierTime_spec {K : ℕ} {x : ℕ → ℕ}
    (hx : ∃ m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, K ≤ k → 1 ≤ x (m + k) ∧ x (m + k) ≤ k) :
    ∀ k : ℕ, K ≤ k → 1 ≤ x (windowBarrierTime K x + k) ∧ x (windowBarrierTime K x + k) ≤ k := by
  have hx' : ∃ m : ℕ, 1 ≤ m ∧ (shift ℕ)^[m] x ∈ windowBarrierSet K := by
    obtain ⟨m, hm, h⟩ := hx
    refine ⟨m, hm, fun k hk => ?_⟩
    rw [shift_iterate_apply, Nat.add_comm]
    exact h k hk
  intro k hk
  have hmem := shift_iterate_firstShiftHit_mem hx' k hk
  rwa [shift_iterate_apply, Nat.add_comm] at hmem

lemma windowBarrierTime_min {K m : ℕ} {x : ℕ → ℕ} (hm : 1 ≤ m)
    (hx : ∀ k : ℕ, K ≤ k → 1 ≤ x (m + k) ∧ x (m + k) ≤ k) :
    windowBarrierTime K x ≤ m := by
  refine firstShiftHit_min hm fun k hk => ?_
  rw [shift_iterate_apply, Nat.add_comm]
  exact hx k hk

lemma windowBarrierTime_eq_one_of_not {K : ℕ} {x : ℕ → ℕ}
    (hx : ¬∃ m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, K ≤ k → 1 ≤ x (m + k) ∧ x (m + k) ≤ k) :
    windowBarrierTime K x = 1 := by
  refine firstShiftHit_eq_one_of_not fun ⟨m, hm, h⟩ => hx ⟨m, hm, fun k hk => ?_⟩
  have hk' := h k hk
  rwa [shift_iterate_apply, Nat.add_comm] at hk'

private lemma measurableSet_windowBarrierSet (K : ℕ) : MeasurableSet (windowBarrierSet K) := by
  have heq : windowBarrierSet K =
      ⋂ k : ℕ, ⋂ (_ : K ≤ k), (fun x : ℕ → ℕ => x k) ⁻¹' Set.Icc 1 k := by
    ext x; simp [windowBarrierSet]
  rw [heq]
  exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
    (measurable_pi_apply k) measurableSet_Icc

lemma measurable_windowBarrierTime (K : ℕ) : Measurable (windowBarrierTime K) :=
  measurable_firstShiftHit (measurableSet_windowBarrierSet K)

lemma windowBarrierTime_congr_pos {K : ℕ} {x y : ℕ → ℕ}
    (hxy : ∀ j : ℕ, 1 ≤ j → x j = y j) :
    windowBarrierTime K x = windowBarrierTime K y := by
  by_cases hx : ∃ m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, K ≤ k → 1 ≤ x (m + k) ∧ x (m + k) ≤ k
  · have hy : ∃ m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, K ≤ k → 1 ≤ y (m + k) ∧ y (m + k) ≤ k := by
      obtain ⟨m, hm, h⟩ := hx
      refine ⟨m, hm, fun k hk => ?_⟩
      rw [← hxy (m + k) (by omega)]
      exact h k hk
    refine le_antisymm ?_ ?_
    · refine windowBarrierTime_min (one_le_windowBarrierTime K y) fun k hk => ?_
      rw [hxy _ (by have := one_le_windowBarrierTime K y; omega)]
      exact windowBarrierTime_spec hy k hk
    · refine windowBarrierTime_min (one_le_windowBarrierTime K x) fun k hk => ?_
      rw [← hxy _ (by have := one_le_windowBarrierTime K x; omega)]
      exact windowBarrierTime_spec hx k hk
  · have hy : ¬∃ m : ℕ, 1 ≤ m ∧ ∀ k : ℕ, K ≤ k → 1 ≤ y (m + k) ∧ y (m + k) ≤ k := by
      rintro ⟨m, hm, h⟩
      refine hx ⟨m, hm, fun k hk => ?_⟩
      rw [hxy (m + k) (by omega)]
      exact h k hk
    rw [windowBarrierTime_eq_one_of_not hx, windowBarrierTime_eq_one_of_not hy]

private lemma ae_exists_shift_iterate_mem_of_measure_pos (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {S : Set (ℕ → ℕ)} (hS_meas : MeasurableSet S)
    (hS_pos : 0 < (Measure.infinitePi fun _ : ℕ => μ) S) :
    ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ => μ, ∃ m : ℕ, 1 ≤ m ∧ (shift ℕ)^[m] x ∈ S := by
  let ρ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  let E : Set (ℕ → ℕ) := ⋃ m : ℕ, (shift ℕ)^[m + 1] ⁻¹' S
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun m => measurableSet_shift_iterate_preimage hS_meas (m + 1)
  have hE_sub : shift ℕ ⁻¹' E ⊆ E := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_iUnion, E] at hx ⊢
    obtain ⟨m, hm⟩ := hx
    exact ⟨m + 1, by rwa [Function.iterate_succ_apply]⟩
  have herg := (Measure.ergodic_shift_infinitePi_const μ).ae_empty_or_univ_of_preimage_ae_le
    hE_meas.nullMeasurableSet hE_sub.eventuallySubset
  have hE_pos : 0 < ρ E := by
    have hmp := (Measure.ergodic_shift_infinitePi_const μ).toMeasurePreserving
    have hsub1 : shift ℕ ⁻¹' S ⊆ E := fun x hx => Set.mem_iUnion.2 ⟨0, by simpa using hx⟩
    calc
      0 < ρ S := hS_pos
      _ = ρ (shift ℕ ⁻¹' S) := (hmp.measure_preimage hS_meas.nullMeasurableSet).symm
      _ ≤ ρ E := measure_mono hsub1
  rcases herg with hzero | huniv
  · exact absurd (by simpa using measure_congr hzero) hE_pos.ne'
  · have hae : ∀ᵐ x ∂ρ, x ∈ E := by
      rw [ae_iff]
      have hcompl : Eᶜ =ᵐ[ρ] (∅ : Set (ℕ → ℕ)) := by
        filter_upwards [huniv] with x hx
        simp [hx]
      simpa [Set.compl_def] using measure_congr hcompl
    filter_upwards [hae] with x hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
    exact ⟨m + 1, by omega, hm⟩

private lemma exists_nat_barrier_infinitePi (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hpos : μ {0} = 0) (hint : Summable (fun k : ℕ => pProb μ (k + 1))) :
    ∃ K : ℕ, 1 ≤ K ∧ (1 / 2 : ℝ≥0∞) ≤ (Measure.infinitePi fun _ : ℕ => μ) (windowBarrierSet K) := by
  let ρ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  let S := ∑' k : ℕ, pProb μ (k + 1)
  have htail_lim : Tendsto (fun K : ℕ => ∑' k : ℕ, pProb μ (K + k + 1)) atTop (𝓝 0) := by
    have hsum_nat := hint.hasSum.tendsto_sum_nat
    have heq : (fun K : ℕ => ∑' k : ℕ, pProb μ (K + k + 1)) =
        fun K : ℕ => S - ∑ k ∈ Finset.range K, pProb μ (k + 1) := by
      ext K
      have hadd := hint.sum_add_tsum_nat_add K
      have hcomm : (fun i : ℕ => pProb μ (i + K + 1)) = fun i : ℕ => pProb μ (K + i + 1) := by
        ext i; ring_nf
      rw [hcomm] at hadd
      dsimp [S]; linarith
    rw [heq]
    have hsub := (tendsto_const_nhds (x := S)).sub hsum_nat
    rwa [sub_self] at hsub
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 ((tendsto_order.1 htail_lim).2 (1 / 2) (by norm_num))
  let K : ℕ := max 1 K₀
  have hK_tail : ∑' k : ℕ, pProb μ (K + k + 1) < 1 / 2 := hK₀ K (le_max_right 1 K₀)
  refine ⟨K, le_max_left 1 K₀, ?_⟩
  have hcompl_eq : (windowBarrierSet K)ᶜ ⊆
      (⋃ k : ℕ, {x : ℕ → ℕ | x k = 0}) ∪
      (⋃ j : ℕ, {x : ℕ → ℕ | K + j + 1 ≤ x (K + j)}) := by
    intro x hx
    simp only [windowBarrierSet, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall,
      not_and, not_le] at hx
    obtain ⟨k, hk, hbad⟩ := hx
    by_cases hx0 : x k = 0
    · exact Or.inl (Set.mem_iUnion.2 ⟨k, hx0⟩)
    · have hgt : k + 1 ≤ x k := hbad (Nat.one_le_iff_ne_zero.2 hx0)
      refine Or.inr (Set.mem_iUnion.2 ⟨k - K, ?_⟩)
      have hkk : K + (k - K) = k := by omega
      simpa only [Set.mem_ofPred_eq, hkk] using hgt
  have hzero0 : ρ (⋃ k : ℕ, {x : ℕ → ℕ | x k = 0}) = 0 := by
    refine measure_iUnion_null fun k => ?_
    have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) k
    change ρ ((fun x : ℕ → ℕ => x k) ⁻¹' {0}) = 0
    rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton 0), hmap, hpos]
  have htail_le : ρ (⋃ j : ℕ, {x : ℕ → ℕ | K + j + 1 ≤ x (K + j)}) ≤ 1 / 2 := by
    have h1 := measure_iUnion_le (μ := ρ) (fun j : ℕ => {x : ℕ → ℕ | K + j + 1 ≤ x (K + j)})
    have h2 : ∀ j : ℕ, ρ {x : ℕ → ℕ | K + j + 1 ≤ x (K + j)} =
        ENNReal.ofReal (pProb μ (K + j + 1)) := fun j => by
      have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) (K + j)
      change ρ ((fun x : ℕ → ℕ => x (K + j)) ⁻¹' Set.Ici (K + j + 1)) = _
      rw [← Measure.map_apply (measurable_pi_apply (K + j)) measurableSet_Ici, hmap,
        pProb_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp_rw [h2] at h1
    have hsum : Summable (fun j : ℕ => pProb μ (K + j + 1)) := by
      have := hint.comp_injective (add_left_injective K)
      simpa only [Function.comp_def, Nat.add_assoc, Nat.add_comm K] using this
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => pProb_nonneg μ _) hsum] at h1
    have hhalf : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat]
    exact h1.trans ((ENNReal.ofReal_le_ofReal hK_tail.le).trans_eq hhalf)
  have hcompl_le : ρ (windowBarrierSet K)ᶜ ≤ 1 / 2 := by
    calc
      ρ (windowBarrierSet K)ᶜ ≤
          ρ (⋃ k : ℕ, {x : ℕ → ℕ | x k = 0}) +
            ρ (⋃ j : ℕ, {x : ℕ → ℕ | K + j + 1 ≤ x (K + j)}) :=
        (measure_mono hcompl_eq).trans (measure_union_le _ _)
      _ ≤ 0 + 1 / 2 := add_le_add hzero0.le htail_le
      _ = 1 / 2 := zero_add _
  have hadd : ρ (windowBarrierSet K) + ρ (windowBarrierSet K)ᶜ = 1 := by
    rw [measure_add_measure_compl (measurableSet_windowBarrierSet K), measure_univ]
  by_contra hlt
  push Not at hlt
  have hbad : ρ (windowBarrierSet K) + ρ (windowBarrierSet K)ᶜ < 1 := by
    calc
      ρ (windowBarrierSet K) + ρ (windowBarrierSet K)ᶜ < 1 / 2 + ρ (windowBarrierSet K)ᶜ :=
        ENNReal.add_lt_add_right (measure_ne_top _ _) hlt
      _ ≤ 1 / 2 + 1 / 2 := add_le_add le_rfl hcompl_le
      _ = 1 := ENNReal.add_halves 1
  exact hbad.ne hadd

private lemma path_map_eq_infinitePi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hid : ∀ k, IdentDistrib (Z k) (Z 0) P P) (m : ℕ) :
    P.map (fun ω k => Z (m + k) ω) = Measure.infinitePi fun _ : ℕ => P.map (Z 0) := by
  have hindep' : iIndepFun (fun k ω => Z (m + k) ω) P :=
    hindep.precomp (fun _ _ h => Nat.add_left_cancel h)
  rw [hindep'.map_fun_eq_infinitePi_map (fun k => hZ (m + k))]
  congr 1
  ext k s hs
  rw [(hid (m + k)).map_eq]

private lemma ae_firstShiftHit_of_infinitePi_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hid : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    {S : Set (ℕ → ℕ)} (hS_meas : MeasurableSet S)
    (hS_pos : 0 < (Measure.infinitePi fun _ : ℕ => P.map (Z 0)) S) (m : ℕ) :
    ∀ᵐ ω ∂P, ∃ r : ℕ, 1 ≤ r ∧ (shift ℕ)^[r] (fun k => Z (m + k) ω) ∈ S := by
  let Φm : Ω → (ℕ → ℕ) := fun ω k => Z (m + k) ω
  have hΦm : Measurable Φm := measurable_pi_iff.2 fun k => hZ (m + k)
  have hmap : P.map Φm = Measure.infinitePi fun _ : ℕ => P.map (Z 0) :=
    path_map_eq_infinitePi hZ hindep hid m
  have hae := ae_exists_shift_iterate_mem_of_measure_pos (P.map (Z 0)) hS_meas hS_pos
  rw [← hmap] at hae
  exact ae_of_ae_map hΦm.aemeasurable hae

lemma identDistrib_windowBarrierTime_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hid : ∀ k, IdentDistrib (Z k) (Z 0) P P) (K n : ℕ) :
    IdentDistrib (fun ω => windowBarrierTime K (fun k => Z (n + k) ω))
      (fun ω => windowBarrierTime K (fun k => Z k ω)) P P := by
  let Φn : Ω → (ℕ → ℕ) := fun ω k => Z (n + k) ω
  let Φ0 : Ω → (ℕ → ℕ) := fun ω k => Z k ω
  have hΦn : Measurable Φn := measurable_pi_iff.2 fun k => hZ (n + k)
  have hΦ0 : Measurable Φ0 := measurable_pi_iff.2 hZ
  have hm := measurable_windowBarrierTime K
  refine ⟨(hm.comp hΦn).aemeasurable, (hm.comp hΦ0).aemeasurable, ?_⟩
  change P.map (windowBarrierTime K ∘ Φn) = P.map (windowBarrierTime K ∘ Φ0)
  rw [← Measure.map_map hm hΦn, ← Measure.map_map hm hΦ0]
  have h0 : P.map Φ0 = Measure.infinitePi fun _ : ℕ => P.map (Z 0) := by
    simpa [Φ0] using path_map_eq_infinitePi hZ hindep hid 0
  rw [path_map_eq_infinitePi hZ hindep hid n, h0]

private lemma integrable_iff_summable_pProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℕ} (hX : Measurable X) :
    Integrable (fun ω => (X ω : ℝ)) P ↔ Summable (fun k : ℕ => pProb (P.map X) (k + 1)) := by
  rw [integrable_natCast_iff_summable_tail hX]
  have heq : (fun k : ℕ => P.real {ω | k + 1 ≤ X ω}) =
      fun k : ℕ => pProb (P.map X) (k + 1) := by
    ext k
    rw [pProb_def, measureReal_def, measureReal_def, Measure.map_apply hX measurableSet_Ici]
    rfl
  rw [heq]

/-! ### Finite-window barrier lemma (without `q_1 > 0`) and Theorem 1 -/

/-- Shifted finite-window barrier lemma using `windowBarrierTime` without assuming `q_1 > 0`:
for deterministic `K ≥ 1` and every shift `m : ℕ`, almost surely all `n ≥ m + M_m + K` reach
some vertex in `[m + M_m, m + M_m + K)`. -/
lemma exists_windowBarrierTime_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hid : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hpos : P.map (Z 0) {0} = 0) (hint : Integrable (fun ω => (Z 0 ω : ℝ)) P) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ n : ℕ,
      m + windowBarrierTime K (fun k => Z (m + k) ω) + K ≤ n →
        ∃ j ∈ Finset.Ico (m + windowBarrierTime K (fun k => Z (m + k) ω))
          (m + windowBarrierTime K (fun k => Z (m + k) ω) + K),
          (j : ℤ) ∈ zChain (fun k => Z k ω) n := by
  let μ : Measure ℕ := P.map (Z 0)
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0).aemeasurable).2 ‹_›
  have hsum : Summable (fun k : ℕ => pProb μ (k + 1)) :=
    (integrable_iff_summable_pProb (hZ 0)).1 hint
  obtain ⟨K, hK1, hK_pos⟩ := exists_nat_barrier_infinitePi μ hpos hsum
  have hS_pos : 0 < (Measure.infinitePi fun _ : ℕ => μ) (windowBarrierSet K) :=
    lt_of_lt_of_le (by norm_num) hK_pos
  refine ⟨K, hK1, fun m => ?_⟩
  have hae := ae_firstShiftHit_of_infinitePi_pos hZ hindep hid
    (measurableSet_windowBarrierSet K) hS_pos m
  filter_upwards [hae] with ω hω
  let Mω := windowBarrierTime K (fun k => Z (m + k) ω)
  have hex : ∃ r : ℕ, 1 ≤ r ∧ ∀ k : ℕ, K ≤ k →
      1 ≤ (fun j => Z (m + j) ω) (r + k) ∧ (fun j => Z (m + j) ω) (r + k) ≤ k := by
    obtain ⟨r, hr, hmem⟩ := hω
    refine ⟨r, hr, fun k hk => ?_⟩
    have := hmem k hk
    rwa [shift_iterate_apply, Nat.add_comm k r] at this
  have hbar : ∀ k : ℕ, K ≤ k → (fun r => Z (m + r) ω) (Mω + k) ≤ k := fun k hk =>
    (windowBarrierTime_spec (x := fun j => Z (m + j) ω) hex k hk).2
  intro n hn
  have hsub_le : Mω + K ≤ n - m := by omega
  obtain ⟨j', hj'_mem, hj'_chain⟩ := exists_mem_zChain_of_barrier (s := fun r => Z (m + r) ω)
    (M := Mω) hK1 hbar (n - m) hsub_le
  rw [Finset.mem_Ico] at hj'_mem
  have hj'1 : 1 ≤ j' := (one_le_windowBarrierTime K _).trans hj'_mem.1
  exact ⟨m + j', Finset.mem_Ico.2 ⟨by omega, by omega⟩,
    mem_zChain_of_mem_zChain_shift hj'1 hj'_chain⟩

/-- Finite-window barrier lemma without `q_1 > 0`: there exist a deterministic `K ≥ 1` and a
measurable `M : Ω → ℕ` with `∀ ω, 1 ≤ M ω` such that a.s. every `n ≥ M ω + K` reaches some vertex
in `[M ω, M ω + K)` along `zChain`. -/
theorem exists_window_barrier_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k))
    (hindep : iIndepFun Z P) (hid : ∀ k, IdentDistrib (Z k) (Z 0) P P)
    (hpos : P.map (Z 0) {0} = 0) (hint : Integrable (fun ω => (Z 0 ω : ℝ)) P) :
    ∃ K : ℕ, ∃ M : Ω → ℕ, 1 ≤ K ∧ Measurable M ∧ (∀ ω, 1 ≤ M ω) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, M ω + K ≤ n →
        ∃ j ∈ Finset.Ico (M ω) (M ω + K), (j : ℤ) ∈ zChain (fun k => Z k ω) n) := by
  obtain ⟨K, hK1, hbar⟩ := exists_windowBarrierTime_of_integrable hZ hindep hid hpos hint
  refine ⟨K, fun ω => windowBarrierTime K (fun k => Z k ω), hK1,
    (measurable_windowBarrierTime K).comp (measurable_pi_iff.2 hZ),
    fun ω => one_le_windowBarrierTime K _, ?_⟩
  filter_upwards [hbar 0] with ω hω n hn
  simpa only [Nat.zero_add] using hω n (by simpa only [Nat.zero_add] using hn)

/-- Theorem 1 of Broutin–Devroye–Lugosi–Oliveira (`Surf2arXiv.tex:646-651`):
when `E Z < ∞` and `q_1 > 0`, there is a positive a.s. finite random variable `N` such that
`N ∈ T_n^Z` for all `n ≥ N` almost surely. -/
theorem th1_surf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hid : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hpos : P.map (Z 0) {0} = 0)
    (hint : Integrable (fun ω => (Z 0 ω : ℝ)) P) (hq1 : 0 < qProb (P.map (Z 0)) 1) :
    ∃ N : Ω → ℕ, Measurable N ∧ (∀ ω, 1 ≤ N ω) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, N ω ≤ n → (N ω : ℤ) ∈ zChain (fun k => Z k ω) n) := by
  let μ : Measure ℕ := P.map (Z 0)
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0).aemeasurable).2 ‹_›
  have hsum : Summable (fun k : ℕ => pProb μ (k + 1)) :=
    (integrable_iff_summable_pProb (hZ 0)).1 hint
  obtain ⟨K, hK1, hK_pos⟩ := exists_nat_barrier_infinitePi μ hpos hsum
  let ρ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  let B₁ : Set (ℕ → ℕ) := {x : ℕ → ℕ | ∀ k ∈ Finset.Ico 1 K, x k = 1}
  let S₁ : Set (ℕ → ℕ) := B₁ ∩ windowBarrierSet K
  have hB₁_eq_iInter : B₁ = ⋂ k ∈ Finset.Ico 1 K, (fun x : ℕ → ℕ => x k) ⁻¹' {1} := by
    ext x; simp [B₁]
  have hB₁_meas : MeasurableSet B₁ := by
    rw [hB₁_eq_iInter]
    exact MeasurableSet.biInter (Finset.Ico 1 K).countable_toSet fun k _ =>
      (measurable_pi_apply k) (measurableSet_singleton 1)
  have hS₁_meas : MeasurableSet S₁ := hB₁_meas.inter (measurableSet_windowBarrierSet K)
  have hind_blocks : IndepFun (fun x : ℕ → ℕ => (Finset.Ico 1 K : Set ℕ).domRestrict x)
      (fun x : ℕ → ℕ => ({k : ℕ | K ≤ k} : Set ℕ).domRestrict x) ρ := by
    refine indepFun_domRestrict_infinitePi (fun _ : ℕ => μ) ?_
    rw [Set.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_coe, Finset.mem_Ico] at hk1
    simp only [Set.mem_ofPred_eq] at hk2
    omega
  have hB₁_sub_meas : MeasurableSet {y : ↥(Finset.Ico 1 K : Set ℕ) → ℕ | ∀ k, y k = 1} := by
    have heq : {y : ↥(Finset.Ico 1 K : Set ℕ) → ℕ | ∀ k, y k = 1} =
        ⋂ k, (fun y : ↥(Finset.Ico 1 K : Set ℕ) → ℕ => y k) ⁻¹' {1} := by ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun k => (measurable_pi_apply k) (measurableSet_singleton 1)
  have hB₂_sub_meas :
      MeasurableSet {y : ↥({k : ℕ | K ≤ k} : Set ℕ) → ℕ | ∀ k, 1 ≤ y k ∧ y k ≤ k.1} := by
    have heq : {y : ↥({k : ℕ | K ≤ k} : Set ℕ) → ℕ | ∀ k, 1 ≤ y k ∧ y k ≤ k.1} =
        ⋂ k : ↥({k : ℕ | K ≤ k} : Set ℕ),
          (fun y : ↥({k : ℕ | K ≤ k} : Set ℕ) → ℕ => y k) ⁻¹' Set.Icc 1 k.1 := by ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun k => (measurable_pi_apply k) measurableSet_Icc
  have hmul : ρ S₁ = ρ B₁ * ρ (windowBarrierSet K) := by
    have hB₁_eq : B₁ = (fun x : ℕ → ℕ => (Finset.Ico 1 K : Set ℕ).domRestrict x) ⁻¹'
        {y : ↥(Finset.Ico 1 K : Set ℕ) → ℕ | ∀ k, y k = 1} := by ext x; simp [B₁]
    have hB₂_eq : windowBarrierSet K =
        (fun x : ℕ → ℕ => ({k : ℕ | K ≤ k} : Set ℕ).domRestrict x) ⁻¹'
          {y : ↥({k : ℕ | K ≤ k} : Set ℕ) → ℕ | ∀ k, 1 ≤ y k ∧ y k ≤ k.1} := by
      ext x; simp [windowBarrierSet]
    change ρ (B₁ ∩ windowBarrierSet K) = _
    rw [hB₁_eq, hB₂_eq]
    exact hind_blocks.measure_inter_preimage_eq_mul _ _ hB₁_sub_meas hB₂_sub_meas
  have hB₁_val : ρ B₁ = (μ {1}) ^ (K - 1) := by
    rw [hB₁_eq_iInter, (iIndepFun_eval_infinitePi (fun _ : ℕ => μ)).meas_biInter
      (S := Finset.Ico 1 K) (s := fun k => (fun x : ℕ → ℕ => x k) ⁻¹' {1})
      fun k _ => ⟨{1}, measurableSet_singleton 1, rfl⟩]
    have hprod : ∀ k ∈ Finset.Ico 1 K, ρ ((fun x : ℕ → ℕ => x k) ⁻¹' {1}) = μ {1} := fun k _ => by
      have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) k
      rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton 1), hmap]
    rw [Finset.prod_congr rfl hprod, Finset.prod_const, Nat.card_Ico]
  have hq1_pos : 0 < μ {1} := by
    rw [qProb_def, measureReal_def] at hq1
    exact pos_iff_ne_zero.2 fun h0 => by
      rw [h0, ENNReal.toReal_zero] at hq1
      exact lt_irrefl 0 hq1
  have hS₁_pos : 0 < ρ S₁ := by
    rw [hmul, hB₁_val]
    exact ENNReal.mul_pos (ENNReal.pow_pos hq1_pos _).ne'
      (lt_of_lt_of_le (by norm_num) hK_pos).ne'
  let N : Ω → ℕ := fun ω => firstShiftHit S₁ (fun k => Z k ω)
  refine ⟨N, (measurable_firstShiftHit hS₁_meas).comp (measurable_pi_iff.2 hZ),
    fun ω => one_le_firstShiftHit S₁ _, ?_⟩
  have hae := ae_firstShiftHit_of_infinitePi_pos hZ hindep hid hS₁_meas hS₁_pos 0
  filter_upwards [hae] with ω hω
  have hhit : (shift ℕ)^[N ω] (fun k => Z k ω) ∈ S₁ := by
    simpa [N] using shift_iterate_firstShiftHit_mem (S := S₁) hω
  have hones : ∀ k ∈ Finset.Ico 1 K, Z (N ω + k) ω = 1 := fun k hk => by
    have := hhit.1 k hk
    rwa [shift_iterate_apply, Nat.add_comm] at this
  have hbar : ∀ k : ℕ, K ≤ k → Z (N ω + k) ω ≤ k := fun k hk => by
    have := (hhit.2 k hk).2
    rwa [shift_iterate_apply, Nat.add_comm] at this
  intro n hn
  by_cases hlt : n < N ω + K
  · have hd : n - N ω < K := by omega
    have hadd : N ω + (n - N ω) = n := by omega
    simpa [hadd] using zChain_add_of_ones (z := fun k => Z k ω) hones hd
  · obtain ⟨j, hj_mem, hj_chain⟩ :=
      exists_mem_zChain_of_barrier (s := fun k => Z k ω) (M := N ω) hK1 hbar n (by omega)
    rw [Finset.mem_Ico] at hj_mem
    have hj_reach : (N ω : ℤ) ∈ zChain (fun k => Z k ω) j := by
      have hd : j - N ω < K := by omega
      have hadd : N ω + (j - N ω) = j := by omega
      simpa [hadd] using zChain_add_of_ones (z := fun k => Z k ω) hones hd
    exact zChain_subset_of_mem hj_chain hj_reach

/-! ### Corollary 1 (two-choice shortest-edge chain) -/

private lemma iIndepFun_min_of_bool_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z W : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => cond p.1 (Z p.2) (W p.2)) P) :
    iIndepFun (fun k ω => min (Z k ω) (W k ω)) P := by
  let F : Bool × ℕ → Ω → ℕ := fun p => cond p.1 (Z p.2) (W p.2)
  have hF : ∀ p, Measurable (F p) := fun p => by
    dsimp [F]
    cases p.1
    · exact hW p.2
    · exact hZ p.2
  let B : ℕ → Set (Bool × ℕ) := fun k => {(true, k), (false, k)}
  have hmin_meas : ∀ k, Measurable[blockSigma F (B k)] (fun ω => min (Z k ω) (W k ω)) := fun k =>
    (measurable_blockSigma_of_mem (Z := F) (i := (true, k)) (by simp [B])).min
      (measurable_blockSigma_of_mem (Z := F) (i := (false, k)) (by simp [B]))
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  induction s using Finset.induction_on with
  | empty => simp [hindep.isProbabilityMeasure.measure_univ]
  | @insert a s ha ih =>
    have hsets_s : ∀ i ∈ s, MeasurableSet (sets i) := fun i hi =>
      hsets i (Finset.mem_insert_of_mem hi)
    have h1 : MeasurableSet[blockSigma F (B a)]
        ((fun ω => min (Z a ω) (W a ω)) ⁻¹' sets a) :=
      (hmin_meas a) (hsets a (Finset.mem_insert_self a s))
    have h2 : MeasurableSet[blockSigma F (⋃ i ∈ s, B i)]
        (⋂ i ∈ s, (fun ω => min (Z i ω) (W i ω)) ⁻¹' sets i) := by
      refine MeasurableSet.biInter s.countable_toSet fun i hi => ?_
      exact ((hmin_meas i).mono (blockSigma_mono (Set.subset_biUnion_of_mem hi)) le_rfl)
        (hsets_s i hi)
    have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) := by
      rw [Set.disjoint_left]
      rintro ⟨b, k⟩ hka hks
      simp only [Set.mem_iUnion, exists_prop] at hks
      rcases hks with ⟨i, his, hki⟩
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hka hki
      rcases hka with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hki with ⟨_, hik⟩ | ⟨_, hik⟩ <;>
        exact ha (hik ▸ his)
    have hind := indep_blockSigma_of_disjoint hindep hF hdisj
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      (hind.indepSet_of_measurableSet h1 h2).measure_inter_eq_mul, ih hsets_s]

/-- Corollary 1 (`Surf2arXiv.tex:661-667`): for two i.i.d. sequences `Z` and `W` with
`E min(Z, W) < ∞` and `q_1 > 0`, there is a positive a.s. finite random variable `N` such that
`N ∈ S_n` for all `n ≥ N` almost surely. -/
theorem corollary_surf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z W : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k)) (hW : ∀ k, Measurable (W k))
    (hindep : iIndepFun (fun p : Bool × ℕ => cond p.1 (Z p.2) (W p.2)) P)
    (hidZ : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hidW : ∀ k, IdentDistrib (W k) (Z 0) P P)
    (hpos : P.map (Z 0) {0} = 0)
    (hint : Integrable (fun ω => ((min (Z 0 ω) (W 0 ω) : ℕ) : ℝ)) P)
    (hq1 : 0 < qProb (P.map (Z 0)) 1) :
    ∃ N : Ω → ℕ, Measurable N ∧ (∀ ω, 1 ≤ N ω) ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, N ω ≤ n →
        (N ω : ℤ) ∈ sChain (fun k => Z k ω) (fun k => W k ω) n) := by
  let Z' : ℕ → Ω → ℕ := fun k ω => min (Z k ω) (W k ω)
  have hZ' : ∀ k, Measurable (Z' k) := fun k => (hZ k).min (hW k)
  have hindep' : iIndepFun Z' P := iIndepFun_min_of_bool_nat hZ hW hindep
  have hZW_indep : ∀ k : ℕ, IndepFun (Z k) (W k) P := fun k => by
    simpa using hindep.indepFun (i := (true, k)) (j := (false, k)) (by simp)
  have hmap_Z' : ∀ k : ℕ, P.map (Z' k) = minLaw 2 (P.map (Z 0)) := fun k => by
    have hidWk : IdentDistrib (W k) (Z k) P P := (hidW k).trans (hidZ k).symm
    rw [minLaw_two_eq_map (hZ k) (hW k) (hZW_indep k) hidWk, (hidZ k).map_eq]
  have hid' : ∀ k, IdentDistrib (Z' k) (Z' 0) P P := fun k =>
    ⟨(hZ' k).aemeasurable, (hZ' 0).aemeasurable, by rw [hmap_Z' k, hmap_Z' 0]⟩
  have hpos' : P.map (Z' 0) {0} = 0 := by
    rw [hmap_Z' 0]
    exact minLaw_zero_eq_zero hpos
  have hq1' : 0 < qProb (P.map (Z' 0)) 1 := by
    rw [qProb_def, measureReal_def, hmap_Z' 0]
    have hμ : IsProbabilityMeasure (P.map (Z 0)) :=
      (Measure.isProbabilityMeasure_map_iff (hZ 0).aemeasurable).2 ‹_›
    have h1 : 0 < P.map (Z 0) {1} := by
      rw [qProb_def, measureReal_def] at hq1
      exact pos_iff_ne_zero.2 fun h0 => by
        rw [h0, ENNReal.toReal_zero] at hq1
        exact lt_irrefl 0 hq1
    exact ENNReal.toReal_pos
      ((minLaw_apply_singleton_pos_iff (c := 2) 1).2 h1).ne' (measure_ne_top _ _)
  obtain ⟨N, hN_meas, hN_pos, hN_ae⟩ := th1_surf hZ' hindep' hid' hpos' hint hq1'
  refine ⟨N, hN_meas, hN_pos, ?_⟩
  filter_upwards [hN_ae] with ω hω n hn
  rw [sChain_def]
  exact hω n hn

/-! ### Theorem 2 (infinite expectation implies all trees are a.s. finite) -/

private def pathPrefixExt (m : ℕ) (y : Set.Iic m → ℕ) (k : ℕ) : ℕ :=
  if hk : k ≤ m then y ⟨k, hk⟩ else 0

private lemma measurable_pathPrefixExt (m : ℕ) : Measurable (pathPrefixExt m) := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases hk : k ≤ m
  · simp only [pathPrefixExt, hk, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp only [pathPrefixExt, hk, ↓reduceDIte]
    exact measurable_const

private lemma measurableSet_piLE_zChain_mem (i : ℤ) {m n : ℕ} (hmn : m ≤ n) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) n]
      {x : ℕ → ℕ | i ∈ zChain x m} := by
  refine Filtration.piLE (X := fun _ : ℕ => ℕ) |>.mono hmn _ ?_
  have heq : {x : ℕ → ℕ | i ∈ zChain x m} =
      Preorder.restrictLe m ⁻¹' (pathPrefixExt m ⁻¹' {y : ℕ → ℕ | i ∈ zChain y m}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [zChain_congr]
    intro k hk1 hk2
    rw [Int.toNat_natCast] at hk2
    simp [pathPrefixExt, hk2]
  rw [heq]
  exact ⟨pathPrefixExt m ⁻¹' {y : ℕ → ℕ | i ∈ zChain y m},
    (measurable_pathPrefixExt m) (measurableSet_zChain_mem i m), rfl⟩

private lemma indepFun_piLE_eval_succ (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ)
    {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ] {g : (ℕ → ℕ) → γ}
    (hg : Measurable[Filtration.piLE (X := fun _ : ℕ => ℕ) n] g) (h : ℕ → δ) :
    IndepFun g (fun x : ℕ → ℕ => h (x (n + 1))) (Measure.infinitePi fun _ : ℕ => μ) := by
  have hind := indepFun_domRestrict_infinitePi (fun _ : ℕ => μ)
    (S := Set.Iic n) (T := {n + 1}) (by simp [Set.disjoint_left]; omega)
  have hg' : Measurable[MeasurableSpace.pi.comap ((Set.Iic n).domRestrict)] g := hg
  have hh' : Measurable[MeasurableSpace.pi.comap (({n + 1} : Set ℕ).domRestrict)]
      (fun x : ℕ → ℕ => h (x (n + 1))) := by
    have hfac : (fun x : ℕ → ℕ => h (x (n + 1))) =
        (fun y : ↥({n + 1} : Set ℕ) → ℕ => h (y ⟨n + 1, Set.mem_singleton _⟩)) ∘
          ({n + 1} : Set ℕ).domRestrict := rfl
    rw [hfac]
    exact ((measurable_of_countable h).comp (measurable_pi_apply _)).comp (comap_measurable _)
  exact indep_of_indep_of_le hind hg'.comap_le hh'.comap_le

private lemma setIntegral_piLE_mul_ind_eval_succ (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) {s : Set (ℕ → ℕ)}
    (hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) n] s)
    {g : (ℕ → ℕ) → ℝ} (hg_meas : Measurable[Filtration.piLE (X := fun _ : ℕ => ℕ) n] g) (a : ℕ) :
    ∫ x in s, g x * (if x (n + 1) = a then (1 : ℝ) else 0)
        ∂Measure.infinitePi (fun _ : ℕ => μ) =
      qProb μ a * ∫ x in s, g x ∂Measure.infinitePi (fun _ : ℕ => μ) := by
  let ρ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  have hind : IndepFun (s.indicator g) (fun x : ℕ → ℕ => if x (n + 1) = a then (1 : ℝ) else 0) ρ :=
    indepFun_piLE_eval_succ μ n (hg_meas.indicator hs)
      (fun y => if y = a then (1 : ℝ) else 0)
  have hs_pi : MeasurableSet s := Filtration.piLE (X := fun _ : ℕ => ℕ) |>.le n s hs
  have h1_aesm : AEStronglyMeasurable (s.indicator g) ρ :=
    ((hg_meas.mono (Filtration.piLE (X := fun _ : ℕ => ℕ) |>.le n) le_rfl).indicator
      hs_pi).aestronglyMeasurable
  have h2_aesm :
      AEStronglyMeasurable (fun x : ℕ → ℕ => if x (n + 1) = a then (1 : ℝ) else 0) ρ :=
    ((measurable_of_countable fun y : ℕ => if y = a then (1 : ℝ) else 0).comp
      (measurable_pi_apply (n + 1))).aestronglyMeasurable
  have hlhs : ∫ x in s, g x * (if x (n + 1) = a then (1 : ℝ) else 0) ∂ρ =
      ∫ x, (s.indicator g * fun x : ℕ → ℕ => if x (n + 1) = a then (1 : ℝ) else 0) x ∂ρ := by
    rw [← integral_indicator hs_pi]
    congr 1; ext x
    by_cases hx : x ∈ s <;> simp [hx]
  have hrhs : ∫ x, (if x (n + 1) = a then (1 : ℝ) else 0) ∂ρ = qProb μ a := by
    have heq : (fun x : ℕ → ℕ => if x (n + 1) = a then (1 : ℝ) else 0) =
        ((fun x : ℕ → ℕ => x (n + 1)) ⁻¹' {a}).indicator (fun _ => (1 : ℝ)) := by
      ext x; simp [Set.indicator]
    rw [heq, integral_indicator ((measurable_pi_apply (n + 1)) (measurableSet_singleton a)),
      setIntegral_const, smul_eq_mul, mul_one]
    have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) (n + 1)
    rw [qProb_def, measureReal_def, measureReal_def,
      ← Measure.map_apply (measurable_pi_apply (n + 1)) (measurableSet_singleton a), hmap]
  rw [hlhs, hind.integral_mul_eq_mul_integral h1_aesm h2_aesm, integral_indicator hs_pi,
    hrhs, mul_comm]

private def surfMartingale (μ : Measure ℕ) (d : ℕ) (n : ℕ) (x : ℕ → ℕ) : ℝ :=
  pProb μ (n + d + 1) +
    ∑ m ∈ Finset.Icc 1 n, pProb μ (n + 1 - m) * if -(d : ℤ) ∈ zChain x m then 1 else 0

private lemma surfMartingale_nonneg (μ : Measure ℕ) (d n : ℕ) (x : ℕ → ℕ) :
    0 ≤ surfMartingale μ d n x := by
  refine add_nonneg (pProb_nonneg μ _)
    (Finset.sum_nonneg fun m _ => mul_nonneg (pProb_nonneg μ _) ?_)
  split_ifs <;> norm_num

private lemma surfMartingale_stronglyAdapted (μ : Measure ℕ) (d : ℕ) :
    StronglyAdapted (Filtration.piLE (X := fun _ : ℕ => ℕ)) (surfMartingale μ d) := by
  intro n
  refine stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun m hm => ?_)
  have hmset := measurableSet_piLE_zChain_mem (-(d : ℤ)) (Finset.mem_Icc.1 hm).2
  have heq : (fun x : ℕ → ℕ => if -(d : ℤ) ∈ zChain x m then (1 : ℝ) else 0) =
      {x : ℕ → ℕ | -(d : ℤ) ∈ zChain x m}.indicator (fun _ => (1 : ℝ)) := by
    ext x; simp [Set.indicator]
  exact stronglyMeasurable_const.mul (heq ▸ stronglyMeasurable_const.indicator hmset)

private lemma surfMartingale_integrable (μ : Measure ℕ) [IsProbabilityMeasure μ] (d n : ℕ) :
    Integrable (surfMartingale μ d n) (Measure.infinitePi fun _ : ℕ => μ) := by
  have hmeas : StronglyMeasurable (surfMartingale μ d n) :=
    (surfMartingale_stronglyAdapted μ d n).mono
      (Filtration.piLE (X := fun _ : ℕ => ℕ) |>.le n)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (1 + (n : ℝ)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (surfMartingale_nonneg μ d n x)]
  refine add_le_add (pProb_le_one μ _) ?_
  calc
    ∑ m ∈ Finset.Icc 1 n, pProb μ (n + 1 - m) * (if -(d : ℤ) ∈ zChain x m then 1 else 0)
        ≤ ∑ _m ∈ Finset.Icc 1 n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun m _ => ?_
      have h1 : pProb μ (n + 1 - m) ≤ 1 := pProb_le_one μ _
      have h2 : (if -(d : ℤ) ∈ zChain x m then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have h0 : 0 ≤ (if -(d : ℤ) ∈ zChain x m then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      nlinarith
    _ = (n : ℝ) := by simp [Nat.card_Icc]

private lemma zChain_succ_indicator_ae (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (d n : ℕ) :
    (fun x : ℕ → ℕ => if -(d : ℤ) ∈ zChain x ((n + 1 : ℕ) : ℤ) then (1 : ℝ) else 0)
      =ᵐ[Measure.infinitePi fun _ : ℕ => μ]
    (fun x : ℕ → ℕ =>
      (if x (n + 1) = n + d + 1 then (1 : ℝ) else 0) +
        ∑ m ∈ Finset.Icc 1 n,
          (if -(d : ℤ) ∈ zChain x m then (1 : ℝ) else 0) *
            (if x (n + 1) = n + 1 - m then (1 : ℝ) else 0)) := by
  let ρ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  have hpos_ae : ∀ᵐ x ∂ρ, 1 ≤ x (n + 1) := by
    rw [ae_iff]
    have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) (n + 1)
    have hset : {x : ℕ → ℕ | ¬1 ≤ x (n + 1)} = (fun x : ℕ → ℕ => x (n + 1)) ⁻¹' {0} := by
      ext x; simp [Nat.one_le_iff_ne_zero]
    rw [hset, ← Measure.map_apply (measurable_pi_apply (n + 1)) (measurableSet_singleton 0),
      hmap, h0]
  filter_upwards [hpos_ae] with x hx
  have hmem_iff : -(d : ℤ) ∈ zChain x ((n : ℤ) + 1) ↔
      x (n + 1) = n + d + 1 ∨
        ∃ m ∈ Finset.Icc 1 n, x (n + 1) = n + 1 - m ∧ -(d : ℤ) ∈ zChain x m := by
    have hn1 : (1 : ℤ) ≤ (n : ℤ) + 1 := by omega
    have htoNat : ((n : ℤ) + 1).toNat = n + 1 := by omega
    have hmax : max (1 : ℤ) (x (n + 1) : ℤ) = (x (n + 1) : ℤ) := by omega
    rw [zChain_pos x hn1, htoNat, hmax, Finset.mem_insert]
    have hneq : (-(d : ℤ)) ≠ (n : ℤ) + 1 := by omega
    simp only [hneq, false_or]
    by_cases hbig : n + 1 ≤ x (n + 1)
    · have hle0 : (n : ℤ) + 1 - (x (n + 1) : ℤ) ≤ 0 := by omega
      rw [zChain_le_zero x hle0, Finset.mem_singleton]
      constructor
      · intro heq; left; omega
      · rintro (heq | ⟨m, hm, hxm, _⟩)
        · omega
        · rw [Finset.mem_Icc] at hm; omega
    · let m₀ : ℕ := n + 1 - x (n + 1)
      have hm₀_mem : m₀ ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hsub_eq : (n : ℤ) + 1 - (x (n + 1) : ℤ) = (m₀ : ℤ) := by omega
      rw [hsub_eq]
      constructor
      · intro hm₀; right; exact ⟨m₀, hm₀_mem, by omega, hm₀⟩
      · rintro (heq | ⟨m, hm, hxm, hmz⟩)
        · omega
        · rw [Finset.mem_Icc] at hm
          have hmm : m = m₀ := by omega
          rwa [← hmm]
  simp only [Nat.cast_add, Nat.cast_one]
  by_cases hbig : n + 1 ≤ x (n + 1)
  · have hsum0 : ∑ m ∈ Finset.Icc 1 n,
        (if -(d : ℤ) ∈ zChain x m then (1 : ℝ) else 0) *
          (if x (n + 1) = n + 1 - m then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun m hm => by
        rw [Finset.mem_Icc] at hm
        simp [show x (n + 1) ≠ n + 1 - m by omega]
    have hiff1 : -(d : ℤ) ∈ zChain x ((n : ℤ) + 1) ↔ x (n + 1) = n + d + 1 := by
      rw [hmem_iff]
      exact ⟨fun h => h.elim id fun ⟨m, hm, _, _⟩ => by
        rw [Finset.mem_Icc] at hm; omega, Or.inl⟩
    simp only [hsum0, add_zero, hiff1]
  · let m₀ : ℕ := n + 1 - x (n + 1)
    have hm₀_mem : m₀ ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hnot_big : x (n + 1) ≠ n + d + 1 := by omega
    have hsum_single : ∑ m ∈ Finset.Icc 1 n,
        (if -(d : ℤ) ∈ zChain x m then (1 : ℝ) else 0) *
          (if x (n + 1) = n + 1 - m then (1 : ℝ) else 0) =
        if -(d : ℤ) ∈ zChain x m₀ then (1 : ℝ) else 0 := by
      rw [Finset.sum_eq_single m₀]
      · simp [show x (n + 1) = n + 1 - m₀ by omega]
      · intro m hm hmm
        rw [Finset.mem_Icc] at hm
        simp [show x (n + 1) ≠ n + 1 - m by omega]
      · intro hnot; exact absurd hm₀_mem hnot
    have hiff2 : -(d : ℤ) ∈ zChain x ((n : ℤ) + 1) ↔ -(d : ℤ) ∈ zChain x m₀ := by
      rw [hmem_iff]
      refine ⟨fun h => h.elim (fun h1 => absurd h1 hnot_big) fun ⟨m, hm, hxm, hmz⟩ => ?_,
        fun h => Or.inr ⟨m₀, hm₀_mem, by omega, h⟩⟩
      rw [Finset.mem_Icc] at hm
      rwa [show m = m₀ by omega] at hmz
    simp only [hsum_single, hnot_big, ↓reduceIte, zero_add, hiff2]

private lemma surfMartingale_martingale (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : μ {0} = 0) (d : ℕ) :
    Martingale (surfMartingale μ d) (Filtration.piLE (X := fun _ : ℕ => ℕ))
      (Measure.infinitePi fun _ : ℕ => μ) := by
  let ρ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  refine martingale_of_setIntegral_eq_succ (surfMartingale_stronglyAdapted μ d)
    (surfMartingale_integrable μ d) fun n s hs => ?_
  have hs_pi : MeasurableSet s := Filtration.piLE (X := fun _ : ℕ => ℕ) |>.le n s hs
  have h1 : pProb μ 1 = 1 := by
    rw [pProb_def, measureReal_def]
    have huniv : Set.Ici 1 = ({0} : Set ℕ)ᶜ := by ext k; simp [Nat.one_le_iff_ne_zero]
    rw [huniv, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), h0, measure_univ]
    simp
  let indM : ℕ → (ℕ → ℕ) → ℝ := fun m x => if -(d : ℤ) ∈ zChain x m then 1 else 0
  have hindM_meas : ∀ m ∈ Finset.Icc 1 n,
      Measurable[Filtration.piLE (X := fun _ : ℕ => ℕ) n] (indM m) := fun m hm => by
    have hmset := measurableSet_piLE_zChain_mem (-(d : ℤ)) (Finset.mem_Icc.1 hm).2
    have heq : indM m = {x : ℕ → ℕ | -(d : ℤ) ∈ zChain x m}.indicator (fun _ => (1 : ℝ)) := by
      ext x; simp [indM, Set.indicator]
    exact heq ▸ measurable_const.indicator hmset
  have hindM_int : ∀ m, Integrable (indM m) ρ := fun m => by
    have heq : indM m = {x : ℕ → ℕ | -(d : ℤ) ∈ zChain x m}.indicator (fun _ => (1 : ℝ)) := by
      ext x; simp [indM, Set.indicator]
    have hsm : StronglyMeasurable (indM m) :=
      heq ▸ stronglyMeasurable_const.indicator (measurableSet_zChain_mem _ m)
    refine Integrable.of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    dsimp only [indM]; split_ifs <;> norm_num
  have hI_succ : ∫ x in s, surfMartingale μ d (n + 1) x ∂ρ =
      pProb μ (n + 1 + d + 1) * ρ.real s +
        (∑ m ∈ Finset.Icc 1 n, pProb μ (n + 2 - m) * ∫ x in s, indM m x ∂ρ) +
        ∫ x in s, indM (n + 1) x ∂ρ := by
    have heq : ∀ x, surfMartingale μ d (n + 1) x =
        pProb μ (n + 1 + d + 1) +
          ((∑ m ∈ Finset.Icc 1 n, pProb μ (n + 2 - m) * indM m x) + indM (n + 1) x) := fun x => by
      simp only [surfMartingale, indM]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h11 : n + 1 + 1 - (n + 1) = 1 := by omega
      rw [h11, h1, one_mul]
      have hsub : ∀ m ∈ Finset.Icc 1 n, n + 1 + 1 - m = n + 2 - m := fun m _ => by omega
      rw [Finset.sum_congr rfl fun m hm => by rw [hsub m hm]]
      ring
    simp_rw [heq]
    have hint1 : Integrable (fun _ : ℕ → ℕ => pProb μ (n + 1 + d + 1)) ρ := integrable_const _
    have hint2 : Integrable (fun x => ∑ m ∈ Finset.Icc 1 n, pProb μ (n + 2 - m) * indM m x) ρ :=
      integrable_finsetSum _ fun m _ => (hindM_int m).const_mul _
    have hint23 : Integrable
        (fun x => (∑ m ∈ Finset.Icc 1 n, pProb μ (n + 2 - m) * indM m x) + indM (n + 1) x) ρ :=
      hint2.add (hindM_int (n + 1))
    rw [integral_add hint1.integrableOn hint23.integrableOn,
      integral_add hint2.integrableOn (hindM_int (n + 1)).integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm (ρ.real s),
      integral_finsetSum _ fun m _ => ((hindM_int m).const_mul _).integrableOn]
    simp_rw [integral_const_mul]
    ring
  have hI_ind_succ : ∫ x in s, indM (n + 1) x ∂ρ =
      qProb μ (n + d + 1) * ρ.real s +
        ∑ m ∈ Finset.Icc 1 n, qProb μ (n + 1 - m) * ∫ x in s, indM m x ∂ρ := by
    rw [setIntegral_congr_ae hs_pi ((zChain_succ_indicator_ae μ h0 d n).mono fun x hx _ => hx)]
    have hq_int : Integrable (fun x : ℕ → ℕ => if x (n + 1) = n + d + 1 then (1 : ℝ) else 0) ρ :=
      Integrable.of_bound
        ((measurable_of_countable fun y : ℕ => if y = n + d + 1 then (1 : ℝ) else 0).comp
          (measurable_pi_apply (n + 1))).stronglyMeasurable.aestronglyMeasurable
        1 (ae_of_all _ fun x => by split_ifs <;> norm_num)
    have hterm_int : ∀ m ∈ Finset.Icc 1 n, Integrable
        (fun x : ℕ → ℕ => indM m x * (if x (n + 1) = n + 1 - m then (1 : ℝ) else 0)) ρ :=
      fun m _ => by
        have h : Integrable
            (fun x : ℕ → ℕ => (if x (n + 1) = n + 1 - m then (1 : ℝ) else 0) * indM m x) ρ := by
          refine (hindM_int m).bdd_mul (c := 1) ?_ (ae_of_all _ fun x => ?_)
          · exact ((measurable_of_countable fun y : ℕ =>
              if y = n + 1 - m then (1 : ℝ) else 0).comp
              (measurable_pi_apply (n + 1))).stronglyMeasurable.aestronglyMeasurable
          · split_ifs <;> norm_num
        simpa only [mul_comm] using h
    rw [integral_add hq_int.integrableOn
        (integrable_finsetSum _ fun m hm => (hterm_int m hm).integrableOn),
      integral_finsetSum _ fun m hm => (hterm_int m hm).integrableOn]
    have hc1 := setIntegral_piLE_mul_ind_eval_succ μ n hs
      (g := fun _ => (1 : ℝ)) measurable_const (n + d + 1)
    simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at hc1
    rw [hc1]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    exact setIntegral_piLE_mul_ind_eval_succ μ n hs (hindM_meas m hm) (n + 1 - m)
  have hI_n : ∫ x in s, surfMartingale μ d n x ∂ρ =
      pProb μ (n + d + 1) * ρ.real s +
        ∑ m ∈ Finset.Icc 1 n, pProb μ (n + 1 - m) * ∫ x in s, indM m x ∂ρ := by
    have hint1 : Integrable (fun _ : ℕ → ℕ => pProb μ (n + d + 1)) ρ := integrable_const _
    have hint2 : Integrable (fun x => ∑ m ∈ Finset.Icc 1 n, pProb μ (n + 1 - m) * indM m x) ρ :=
      integrable_finsetSum _ fun m _ => (hindM_int m).const_mul _
    change ∫ x in s, pProb μ (n + d + 1) +
        ∑ m ∈ Finset.Icc 1 n, pProb μ (n + 1 - m) * indM m x ∂ρ = _
    rw [integral_add hint1.integrableOn hint2.integrableOn, setIntegral_const, smul_eq_mul,
      mul_comm (ρ.real s), integral_finsetSum _ fun m _ => ((hindM_int m).const_mul _).integrableOn]
    simp_rw [integral_const_mul]
  rw [hI_succ, hI_ind_succ, hI_n]
  have hhead : pProb μ (n + 1 + d + 1) * ρ.real s + qProb μ (n + d + 1) * ρ.real s =
      pProb μ (n + d + 1) * ρ.real s := by
    have hsub := pProb_sub_succ μ (n + d + 1)
    have hidx : n + 1 + d + 1 = n + d + 1 + 1 := by omega
    rw [hidx]
    calc
      pProb μ (n + d + 1 + 1) * ρ.real s + qProb μ (n + d + 1) * ρ.real s
          = (pProb μ (n + d + 1 + 1) + qProb μ (n + d + 1)) * ρ.real s := by ring
      _ = pProb μ (n + d + 1) * ρ.real s := by rw [← hsub]; ring
  have htail :
      (∑ m ∈ Finset.Icc 1 n, pProb μ (n + 2 - m) * ∫ x in s, indM m x ∂ρ) +
        (∑ m ∈ Finset.Icc 1 n, qProb μ (n + 1 - m) * ∫ x in s, indM m x ∂ρ) =
      ∑ m ∈ Finset.Icc 1 n, pProb μ (n + 1 - m) * ∫ x in s, indM m x ∂ρ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hsub := pProb_sub_succ μ (n + 1 - m)
    have hidx : n + 2 - m = (n + 1 - m) + 1 := by omega
    rw [hidx]
    calc
      pProb μ (n + 1 - m + 1) * ∫ x in s, indM m x ∂ρ +
          qProb μ (n + 1 - m) * ∫ x in s, indM m x ∂ρ
          = (pProb μ (n + 1 - m + 1) + qProb μ (n + 1 - m)) * ∫ x in s, indM m x ∂ρ := by ring
      _ = pProb μ (n + 1 - m) * ∫ x in s, indM m x ∂ρ := by rw [← hsub]; ring
  linarith

private def infHitsZChain (i : ℤ) : Set (ℕ → ℕ) :=
  {x : ℕ → ℕ | ¬({n : ℕ | 1 ≤ n ∧ i ∈ zChain x n}).Finite}

private lemma infHitsZChain_eq (i : ℤ) :
    infHitsZChain i = ⋂ N : ℕ, ⋃ n ≥ max 1 N, {x : ℕ → ℕ | i ∈ zChain x n} := by
  ext x
  simp only [infHitsZChain, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
  constructor
  · intro hinf_x N
    by_contra hnone
    push Not at hnone
    exact hinf_x ((Finset.finite_toSet (Finset.range (max 1 N))).subset fun n hn => by
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      exact hnone n (by omega) hn.2)
  · intro hfreq hfin
    obtain ⟨B, hB⟩ := hfin.bddAbove
    obtain ⟨n, hn1, hn2⟩ := hfreq (B + 1)
    have hle := hB ⟨by omega, hn2⟩
    omega

private lemma measurableSet_infHitsZChain (i : ℤ) : MeasurableSet (infHitsZChain i) := by
  rw [infHitsZChain_eq]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
    MeasurableSet.iUnion fun _ => measurableSet_zChain_mem i n

private lemma th2_surf_fixed_leaf (μ : Measure ℕ) [IsProbabilityMeasure μ] (h0 : μ {0} = 0)
    (hinf : ¬Summable (fun k : ℕ => pProb μ (k + 1))) (hq1 : 0 < qProb μ 1)
    {i : ℤ} (hi0 : i ≤ 0) :
    (Measure.infinitePi fun _ : ℕ => μ) (infHitsZChain i) = 0 := by
  let ρ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ => μ
  let d : ℕ := (-i).toNat
  have hid : i = -(d : ℤ) := by omega
  have hA_meas : MeasurableSet (infHitsZChain i) := measurableSet_infHitsZChain i
  by_contra hA_ne
  have hA_pos : 0 < ρ (infHitsZChain i) := pos_iff_ne_zero.2 hA_ne
  have hmart := surfMartingale_martingale μ h0 d
  have hbdd : ∀ n : ℕ, eLpNorm (surfMartingale μ d n) 1 ρ ≤ (1 : ℝ≥0∞) := fun n => by
    have hint_n := hmart.integrable n
    rw [eLpNorm_one_eq_lintegral_eNorm hint_n.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint_n]
    have hnorm : ∫ x, ‖surfMartingale μ d n x‖ ∂ρ = ∫ x, surfMartingale μ d n x ∂ρ :=
      integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (surfMartingale_nonneg μ d n x))
    have hint_eq : ∫ x, surfMartingale μ d n x ∂ρ = ∫ x, surfMartingale μ d 0 x ∂ρ := by
      simpa only [Measure.restrict_univ] using
        (hmart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ).symm
    have h0_val : ∫ x, surfMartingale μ d 0 x ∂ρ = pProb μ (d + 1) := by
      have hconst : surfMartingale μ d 0 = fun _ => pProb μ (d + 1) := by
        ext x; simp [surfMartingale]
      rw [hconst, integral_const, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul]
    rw [hnorm, hint_eq, h0_val]
    exact (ENNReal.ofReal_le_ofReal (pProb_le_one μ _)).trans (by simp)
  have hbdd_iSup : (⨆ n : ℕ, eLpNorm (surfMartingale μ d n) 1 ρ) < ∞ :=
    (iSup_le hbdd).trans_lt (by simp)
  have hae_tend := hmart.submartingale.exists_ae_tendsto_of_bdd hbdd_iSup
  have hae_bdd : ∀ᵐ x ∂ρ, ∃ M : ℕ, ∀ n : ℕ, surfMartingale μ d n x ≤ (M : ℝ) := by
    filter_upwards [hae_tend] with x ⟨c, hc⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_order.1 hc).2 (c + 1) (by linarith))
    let C : ℝ := max (c + 1) (Finset.sup' (Finset.range (N₀ + 1))
      ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ fun n => surfMartingale μ d n x)
    obtain ⟨M, hM⟩ := exists_nat_ge C
    refine ⟨M, fun n => ?_⟩
    by_cases hn : N₀ ≤ n
    · exact (hN₀ n hn).le.trans ((le_max_left _ _).trans hM)
    · exact (Finset.le_sup' (fun k => surfMartingale μ d k x)
        (Finset.mem_range.2 (by omega))).trans ((le_max_right _ _).trans hM)
  let B : ℕ → Set (ℕ → ℕ) := fun M =>
    infHitsZChain i ∩ {x : ℕ → ℕ | ∀ n : ℕ, surfMartingale μ d n x ≤ M}
  have hB_meas : ∀ M, MeasurableSet (B M) := fun M => by
    have heq : {x : ℕ → ℕ | ∀ n : ℕ, surfMartingale μ d n x ≤ (M : ℝ)} =
        ⋂ n : ℕ, (surfMartingale μ d n) ⁻¹' Set.Iic (M : ℝ) := by ext; simp
    refine hA_meas.inter ?_
    rw [heq]
    exact MeasurableSet.iInter fun n =>
      (hmart.stronglyMeasurable n).mono (Filtration.piLE (X := fun _ : ℕ => ℕ) |>.le n)
        |>.measurable measurableSet_Iic
  have hA_ae_union : infHitsZChain i ≤ᵐ[ρ] ⋃ M : ℕ, B M := by
    filter_upwards [hae_bdd] with x ⟨M, hM⟩ hxA
    exact Set.mem_iUnion.2 ⟨M, hxA, hM⟩
  have hUnion_pos : 0 < ρ (⋃ M : ℕ, B M) :=
    lt_of_lt_of_le hA_pos (measure_mono_ae hA_ae_union)
  obtain ⟨M, hM_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null hUnion_pos.ne'
  let AM : Set (ℕ → ℕ) := B M
  have hAM_real_pos : 0 < ρ.real AM := ENNReal.toReal_pos hM_pos.ne' (measure_ne_top _ _)
  have hdiv : ∃ N : ℕ, (M : ℝ) < ∑ k ∈ Finset.Icc 1 (N + 1), pProb μ k := by
    have hnot_le : ¬∀ m : ℕ, ∑ j ∈ Finset.range m, pProb μ (j + 1) ≤ (M : ℝ) := fun h =>
      hinf (summable_of_sum_range_le (fun _ => pProb_nonneg μ _) h)
    push Not at hnot_le
    obtain ⟨m, hm⟩ := hnot_le
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp only [Finset.range_zero, Finset.sum_empty] at hm
      linarith [Nat.cast_nonneg (α := ℝ) M]
    · refine ⟨m - 1, ?_⟩
      have heq : ∑ j ∈ Finset.range m, pProb μ (j + 1) =
          ∑ k ∈ Finset.Icc 1 (m - 1 + 1), pProb μ k := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
        · intro _ _ _ _ h; omega
        · intro k hk; rw [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.2 (by omega), by omega⟩
        · intro _ _; rfl
      rwa [← heq]
  obtain ⟨N, hN_gt⟩ := hdiv
  let δ : ℝ := (qProb μ 1) ^ N
  have hq1_le : qProb μ 1 ≤ 1 := by rw [qProb_def]; exact measureReal_le_one
  have hδ_pos : 0 < δ := pow_pos hq1 N
  have hδ_le : δ ≤ 1 := pow_le_one₀ hq1.le hq1_le
  let ε : ℝ≥0∞ := ENNReal.ofReal ((δ / 3) * ρ.real AM)
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.2 (mul_pos (div_pos hδ_pos (by norm_num)) hAM_real_pos)
  have hcov : ∃ D : Set (Set (ℕ → ℕ)), D.Countable ∧ D ⊆ measurableCylinders (fun _ => ℕ) ∧
      ρ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
  obtain ⟨C, hC_cyl, hC_diff⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hcov generateFrom_measurableCylinders.symm (hB_meas M) hε_pos
  have hC_nat : ∃ m₀ : ℕ, MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) m₀] C := by
    have hc := hC_cyl
    rw [measurableCylinders_nat] at hc
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop] at hc
    obtain ⟨m₀, S₀, hS₀, rfl⟩ := hc
    refine ⟨m₀, ?_⟩
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact ⟨S₀, hS₀, rfl⟩
  obtain ⟨m₀, hC_piLE⟩ := hC_nat
  let D : ℕ → Set (ℕ → ℕ) := fun j =>
    C ∩ {x : ℕ → ℕ | i ∈ zChain x (m₀ + 1 + j)} ∩
      ⋂ r ∈ Finset.range j, {x : ℕ → ℕ | i ∉ zChain x (m₀ + 1 + r)}
  have hD_piLE : ∀ j : ℕ,
      MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) (m₀ + 1 + j)] (D j) := fun j => by
    refine ((Filtration.piLE (X := fun _ : ℕ => ℕ) |>.mono (by omega : m₀ ≤ m₀ + 1 + j) _
      hC_piLE).inter (measurableSet_piLE_zChain_mem i (by omega : m₀ + 1 + j ≤ m₀ + 1 + j))).inter
      (MeasurableSet.biInter (Finset.range j).countable_toSet fun r hr => ?_)
    have hrlt : r < j := Finset.mem_range.1 hr
    exact (measurableSet_piLE_zChain_mem i (by omega : m₀ + 1 + r ≤ m₀ + 1 + j)).compl
  have hD_meas : ∀ j : ℕ, MeasurableSet (D j) := fun j =>
    Filtration.piLE (X := fun _ : ℕ => ℕ) |>.le (m₀ + 1 + j) _ (hD_piLE j)
  have hD_disj : Pairwise fun j₁ j₂ => Disjoint (D j₁) (D j₂) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hlt
    · have hmem2 := hx2.2
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at hmem2
      exact hmem2 j₁ hlt hx1.1.2
    · exact hne rfl
    · have hmem1 := hx1.2
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at hmem1
      exact hmem1 j₂ hlt hx2.1.2
  have hAM_inter_sub : AM ∩ C ⊆ ⋃ j : ℕ, D j := by
    intro x ⟨hxAM, hxC⟩
    have hxA : x ∈ infHitsZChain i := hxAM.1
    rw [infHitsZChain_eq] at hxA
    simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop] at hxA
    obtain ⟨n, hn_ge, hn_chain⟩ := hxA (m₀ + 1)
    have hle : m₀ + 1 ≤ n := (le_max_right 1 (m₀ + 1)).trans hn_ge
    have heq : (m₀ : ℤ) + 1 + ((n - (m₀ + 1) : ℕ) : ℤ) = (n : ℤ) := by omega
    have hex : ∃ j : ℕ, i ∈ zChain x (m₀ + 1 + j) :=
      ⟨n - (m₀ + 1), by rw [heq]; exact hn_chain⟩
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ⟨⟨hxC, Nat.find_spec hex⟩, ?_⟩⟩
    simp only [Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
    intro r hr
    exact Nat.find_min hex hr
  let F : ℕ → Set (ℕ → ℕ) := fun j =>
    {x : ℕ → ℕ | ∀ k ∈ Finset.Icc (m₀ + 1 + j + 1) (m₀ + 1 + j + N), x k = 1}
  have hF_meas : ∀ j : ℕ, MeasurableSet (F j) := fun j => by
    have heq : F j = ⋂ k ∈ Finset.Icc (m₀ + 1 + j + 1) (m₀ + 1 + j + N),
        (fun x : ℕ → ℕ => x k) ⁻¹' {1} := by ext x; simp [F]
    rw [heq]
    exact MeasurableSet.biInter (Finset.Icc _ _).countable_toSet fun k _ =>
      (measurable_pi_apply k) (measurableSet_singleton 1)
  have hF_prob : ∀ j : ℕ, ρ (F j) = ENNReal.ofReal δ := fun j => by
    let n : ℕ := m₀ + 1 + j
    have heq : F j = ⋂ k ∈ Finset.Icc (n + 1) (n + N),
        (fun x : ℕ → ℕ => x k) ⁻¹' {1} := by ext x; simp [F, n]
    rw [heq, (iIndepFun_eval_infinitePi (fun _ : ℕ => μ)).meas_biInter
      (S := Finset.Icc (n + 1) (n + N)) (s := fun k => (fun x : ℕ → ℕ => x k) ⁻¹' {1})
      fun k _ => ⟨{1}, measurableSet_singleton 1, rfl⟩]
    have hprod : ∀ k ∈ Finset.Icc (n + 1) (n + N),
        ρ ((fun x : ℕ → ℕ => x k) ⁻¹' {1}) = μ {1} := fun k _ => by
      have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℕ => μ) k
      rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton 1), hmap]
    rw [Finset.prod_congr rfl hprod, Finset.prod_const, Nat.card_Icc]
    have hcard : n + N + 1 - (n + 1) = N := by omega
    rw [hcard, show δ = (qProb μ 1) ^ N from rfl, qProb_def, measureReal_def,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hDF_indep : ∀ j : ℕ, ρ (D j ∩ F j) = ρ (D j) * ρ (F j) := fun j => by
    let n : ℕ := m₀ + 1 + j
    have hind_blocks := indepFun_domRestrict_infinitePi (fun _ : ℕ => μ)
      (S := Set.Iic n) (T := (Finset.Icc (n + 1) (n + N) : Set ℕ)) (by
        rw [Set.disjoint_left]; intro k hk1 hk2
        simp only [Set.mem_Iic, Finset.mem_coe, Finset.mem_Icc] at hk1 hk2; omega)
    have hF_comap :
        MeasurableSet[MeasurableSpace.pi.comap
          ((Finset.Icc (n + 1) (n + N) : Set ℕ).domRestrict)] (F j) := by
      let S₀ : Set (↥(Finset.Icc (n + 1) (n + N) : Set ℕ) → ℕ) := {y | ∀ k, y k = 1}
      have hS₀ : MeasurableSet S₀ := by
        have heq : S₀ = ⋂ k,
            (fun y : ↥(Finset.Icc (n + 1) (n + N) : Set ℕ) → ℕ => y k) ⁻¹' {1} := by
          ext y; simp [S₀]
        rw [heq]
        exact MeasurableSet.iInter fun k => (measurable_pi_apply k) (measurableSet_singleton 1)
      refine ⟨S₀, hS₀, ?_⟩
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.domRestrict_apply, S₀, F, n]
      exact ⟨fun hx k hk => hx ⟨k, hk⟩, fun hx k => hx k.1 k.2⟩
    obtain ⟨S₁, hS₁, hD_eq⟩ := hD_piLE j
    obtain ⟨S₂, hS₂, hF_eq⟩ := hF_comap
    rw [← hD_eq, ← hF_eq]
    exact hind_blocks.measure_inter_preimage_eq_mul S₁ S₂ hS₁ hS₂
  have hDF_sub : ⋃ j : ℕ, D j ∩ F j ⊆ C \ AM := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_inter_iff] at hx
    obtain ⟨j, hxD, hxF⟩ := hx
    refine ⟨hxD.1.1, fun hxAM => ?_⟩
    let n : ℕ := m₀ + 1 + j
    have hchain_all : ∀ r : ℕ, r ≤ N → i ∈ zChain x (n + r : ℕ) := fun r hr =>
      mem_zChain_add_of_ones hxD.1.2 hxF hr
    have hW_ge : ∑ k ∈ Finset.Icc 1 (N + 1), pProb μ k ≤ surfMartingale μ d (n + N) x := by
      rw [surfMartingale]
      have hsum_sub :
          ∑ m ∈ Finset.Icc n (n + N), pProb μ (n + N + 1 - m) ≤
            ∑ m ∈ Finset.Icc 1 (n + N),
              pProb μ (n + N + 1 - m) * (if -(d : ℤ) ∈ zChain x m then 1 else 0) := by
        calc
          ∑ m ∈ Finset.Icc n (n + N), pProb μ (n + N + 1 - m)
              = ∑ m ∈ Finset.Icc n (n + N),
                  pProb μ (n + N + 1 - m) * (if -(d : ℤ) ∈ zChain x m then 1 else 0) := by
                refine Finset.sum_congr rfl fun m hm => ?_
                rw [Finset.mem_Icc] at hm
                have hm_eq : n + (m - n) = m := by omega
                have hhit := hchain_all (m - n) (by omega)
                rw [hm_eq, hid] at hhit
                simp [hhit]
          _ ≤ ∑ m ∈ Finset.Icc 1 (n + N),
                pProb μ (n + N + 1 - m) * (if -(d : ℤ) ∈ zChain x m then 1 else 0) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun m _ _ => ?_)
            · rw [Finset.mem_Icc] at hm ⊢; exact ⟨by omega, hm.2⟩
            · refine mul_nonneg (pProb_nonneg μ _) ?_; split_ifs <;> norm_num
      have hbij : ∑ k ∈ Finset.Icc 1 (N + 1), pProb μ k =
          ∑ m ∈ Finset.Icc n (n + N), pProb μ (n + N + 1 - m) := by
        refine Finset.sum_bij (fun k _ => n + N + 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro m hm; rw [Finset.mem_Icc] at hm
          exact ⟨n + N + 1 - m, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
      linarith [pProb_nonneg μ (n + N + d + 1)]
    have hW_le : surfMartingale μ d (n + N) x ≤ (M : ℝ) := hxAM.2 (n + N)
    linarith
  have hDF_disj : Pairwise fun j₁ j₂ => Disjoint (D j₁ ∩ F j₁) (D j₂ ∩ F j₂) :=
    fun _ _ hne => (hD_disj hne).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas_union_DF : ρ (⋃ j : ℕ, D j ∩ F j) = ρ (⋃ j : ℕ, D j) * ENNReal.ofReal δ := by
    rw [measure_iUnion hDF_disj (fun j => (hD_meas j).inter (hF_meas j)),
      measure_iUnion hD_disj hD_meas, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun j => by rw [hDF_indep j, hF_prob j]
  have hreal_diff : ρ.real (C ∆ AM) < (δ / 3) * ρ.real AM := by
    rw [measureReal_def]
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hC_diff
    rwa [ENNReal.toReal_ofReal (mul_nonneg (div_nonneg hδ_pos.le (by norm_num))
      measureReal_nonneg)] at hlt
  have hreal_CA : ρ.real (C \ AM) < (δ / 3) * ρ.real AM :=
    (measureReal_mono Set.subset_union_left).trans_lt hreal_diff
  have hreal_AC : ρ.real (AM \ C) < (δ / 3) * ρ.real AM :=
    (measureReal_mono Set.subset_union_right).trans_lt hreal_diff
  have hreal_inter : (2 / 3 : ℝ) * ρ.real AM ≤ ρ.real (AM ∩ C) := by
    have hsub : AM ⊆ (AM ∩ C) ∪ (AM \ C) := fun x hx => by
      by_cases hxC : x ∈ C
      · exact Or.inl ⟨hx, hxC⟩
      · exact Or.inr ⟨hx, hxC⟩
    have hle := (measureReal_mono (μ := ρ) hsub (measure_ne_top ρ _)).trans
      (measureReal_union_le (AM ∩ C) (AM \ C))
    have h1 : (1 - δ / 3) * ρ.real AM ≤ ρ.real (AM ∩ C) := by linarith
    have h2 : (2 / 3 : ℝ) * ρ.real AM ≤ (1 - δ / 3) * ρ.real AM := by nlinarith
    exact h2.trans h1
  have hreal_DF_ge : δ * ρ.real (AM ∩ C) ≤ ρ.real (⋃ j : ℕ, D j ∩ F j) := by
    have h1 : ρ (AM ∩ C) * ENNReal.ofReal δ ≤ ρ (⋃ j : ℕ, D j ∩ F j) := by
      rw [hmeas_union_DF]
      gcongr
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ_pos.le] at h2
    change ρ.real (AM ∩ C) * δ ≤ ρ.real (⋃ j : ℕ, D j ∩ F j) at h2
    linarith
  have hcontra : (2 / 3 : ℝ) * δ * ρ.real AM < (δ / 3) * ρ.real AM := by
    calc
      (2 / 3 : ℝ) * δ * ρ.real AM = δ * ((2 / 3 : ℝ) * ρ.real AM) := by ring
      _ ≤ δ * ρ.real (AM ∩ C) := mul_le_mul_of_nonneg_left hreal_inter hδ_pos.le
      _ ≤ ρ.real (⋃ j : ℕ, D j ∩ F j) := hreal_DF_ge
      _ ≤ ρ.real (C \ AM) := measureReal_mono hDF_sub
      _ < (δ / 3) * ρ.real AM := hreal_CA
  nlinarith

/-- Theorem 2 of Broutin–Devroye–Lugosi–Oliveira (`Surf2arXiv.tex:671-675`):
if `E Z = ∞` and `q_i > 0` for all `i ≥ 1`, then almost surely every tree in the one-choice
forest is finite. -/
theorem th2_surf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℕ} (hZ : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hid : ∀ k, IdentDistrib (Z k) (Z 0) P P) (hpos : P.map (Z 0) {0} = 0)
    (hinf : ¬Integrable (fun ω => (Z 0 ω : ℝ)) P)
    (hq_pos : ∀ i : ℕ, 1 ≤ i → 0 < qProb (P.map (Z 0)) i) :
    P (⋃ i : {i : ℤ // i ≤ 0},
      {ω | ¬({n : ℕ | 1 ≤ n ∧ (i : ℤ) ∈ zChain (fun k => Z k ω) n}).Finite}) = 0 := by
  let μ : Measure ℕ := P.map (Z 0)
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hZ 0).aemeasurable).2 ‹_›
  have hnot_sum : ¬Summable (fun k : ℕ => pProb μ (k + 1)) := by
    rw [← integrable_iff_summable_pProb (hZ 0)]
    exact hinf
  let Φ : Ω → (ℕ → ℕ) := fun ω k => Z k ω
  have hΦ : Measurable Φ := measurable_pi_iff.2 hZ
  have hmap : P.map Φ = Measure.infinitePi fun _ : ℕ => μ := by
    simpa [Φ] using path_map_eq_infinitePi hZ hindep hid 0
  refine measure_iUnion_null fun i => ?_
  have hpre : {ω | ¬({n : ℕ | 1 ≤ n ∧ (i.1 : ℤ) ∈ zChain (fun k => Z k ω) n}).Finite} =
      Φ ⁻¹' infHitsZChain i.1 := rfl
  rw [hpre, ← Measure.map_apply hΦ (measurableSet_infHitsZChain i.1), hmap]
  exact th2_surf_fixed_leaf μ hpos hnot_sum (hq_pos 1 le_rfl) i.2

end Papers.arxiv_2405_10455

end

end
