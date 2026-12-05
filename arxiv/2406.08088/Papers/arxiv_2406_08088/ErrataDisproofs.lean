module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Chávez, Lenin Quiñones Huatangari,
   "Vector valued piecewise continuous almost automorphic functions and some consequences",
   arXiv:2406.08088, https://arxiv.org/abs/2406.08088, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2406_08088.ZAlmostAutomorphic

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Counterexamples for Errata in `arXiv:2406.08088`

This module formalizes compiling counterexamples under standard Lean axioms for two errata in
Chávez and Quiñones Huatangari (2025, `arXiv:2406.08088`):

1. **Unboundedness and unbounded jumps in raw $\mathbb{Z}AA(\mathbb{R}; \mathbb{R})$**:
   Because the paper defines $\mathbb{Z}AA(\mathbb{R}; \mathbb{X})$ without requiring global
   boundedness in $B(\mathbb{R}; \mathbb{X})$, two-sided integer-shift subsequences do not force
   either global boundedness or uniform jump bounds at integers. Using $2$-adic valuation
   profiles on $[n, n + 1)$, we construct:
   - `dyadicSpikeFn`: a continuous, globally unbounded function in $\mathbb{Z}AA(\mathbb{R};
     \mathbb{R})$ (`unbounded_raw_zaa_counterexample`), and
   - `dyadicJumpFn`: a piecewise continuous function in $\mathbb{Z}AA(\mathbb{R}; \mathbb{R})$
     whose integer discontinuity jumps $\|f(n) - f(n^-)\|$ are unbounded
     (`unbounded_jump_raw_zaa_counterexample`).
2. **Transposed arguments in the DEPCA Lipschitz condition**:
   `transposed_lipschitz_counterexample` exhibits a standard $1$-Lipschitz map
   $f : \mathbb{R} \times \mathbb{C} \times \mathbb{C} \to \mathbb{C}$ violating the
   transposed inequality $|f(t, x, y) - f(t, z, w)| \le L_f(|x - y| + |z - w|)$ for every
   $L_f \in \mathbb{R}$.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2406_08088

/-! ### 2-Adic Valuation and Subsequence Helpers -/

section TwoAdicHelpers

private noncomputable def twoVal (m : ℤ) : ℕ := padicValNat 2 m.natAbs

private lemma pow_twoVal_dvd (m : ℤ) : ((2 : ℤ) ^ twoVal m) ∣ m := by
  have hnat : 2 ^ padicValNat 2 m.natAbs ∣ m.natAbs :=
    ⟨m.natAbs.divMaxPow 2, by rw [Nat.mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩
  exact Int.dvd_natAbs.mp (by exact_mod_cast hnat)

private lemma not_pow_twoVal_succ_dvd {m : ℤ} (hm : m ≠ 0) :
    ¬ (((2 : ℤ) ^ (twoVal m + 1)) ∣ m) := by
  intro hdvd
  have hnat : 2 ^ (padicValNat 2 m.natAbs + 1) ∣ m.natAbs := by
    exact_mod_cast Int.dvd_natAbs.mpr hdvd
  rw [Nat.padicValNat_def] at hnat
  have hle : multiplicity 2 m.natAbs + 1 ≤ multiplicity 2 m.natAbs :=
    (Nat.pow_dvd_iff_le_multiplicity (by decide) (Int.natAbs_ne_zero.mpr hm)).mp hnat
  omega

private lemma le_twoVal_of_pow_dvd {m : ℤ} (hm : m ≠ 0) {k : ℕ}
    (hk : ((2 : ℤ) ^ k) ∣ m) : k ≤ twoVal m := by
  have hnat : 2 ^ k ∣ m.natAbs := by exact_mod_cast Int.dvd_natAbs.mpr hk
  rw [twoVal, Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (Int.natAbs_ne_zero.mpr hm)).mp hnat

private lemma twoVal_lt_of_not_pow_dvd {m : ℤ} {k : ℕ}
    (hk : ¬ (((2 : ℤ) ^ k) ∣ m)) : twoVal m < k := by
  by_contra hle
  push Not at hle
  exact hk ((pow_dvd_pow (2 : ℤ) hle).trans (pow_twoVal_dvd m))

private lemma twoVal_add_of_pow_dvd {a b : ℤ} (ha : a ≠ 0)
    (hb : ((2 : ℤ) ^ (twoVal a + 1)) ∣ b) :
    a + b ≠ 0 ∧ twoVal (a + b) = twoVal a := by
  have hk_dvd_b : ((2 : ℤ) ^ twoVal a) ∣ b :=
    (pow_dvd_pow (2 : ℤ) (Nat.le_succ _)).trans hb
  have hk_dvd : ((2 : ℤ) ^ twoVal a) ∣ (a + b) := dvd_add (pow_twoVal_dvd a) hk_dvd_b
  have hk1_ndvd : ¬ (((2 : ℤ) ^ (twoVal a + 1)) ∣ (a + b)) := by
    intro hsum
    have ha_dvd : ((2 : ℤ) ^ (twoVal a + 1)) ∣ a := by
      simpa using dvd_sub hsum hb
    exact not_pow_twoVal_succ_dvd ha ha_dvd
  have hab_ne : a + b ≠ 0 := by
    intro hzero
    rw [hzero] at hk1_ndvd
    exact hk1_ndvd (dvd_zero _)
  refine ⟨hab_ne, le_antisymm ?_ (le_twoVal_of_pow_dvd hab_ne hk_dvd)⟩
  have hlt := twoVal_lt_of_not_pow_dvd hk1_ndvd
  omega

private lemma twoVal_two_pow (k : ℕ) : twoVal ((2 : ℤ) ^ k) = k := by
  have habs : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by simp
  rw [twoVal, habs, Nat.padicValNat_def, multiplicity_base_pow (by decide : 1 < 2) k]

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, φ n ∈ S := by
  have hgt : ∀ M : ℕ, ∃ n, n ∈ S ∧ M < n := Set.infinite_iff_exists_gt.mp hS
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hgt 0)) (fun _ p ↦ Classical.choose (hgt p))
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ (Classical.choose_spec (hgt (φ n))).2, fun n ↦ ?_⟩
  cases n with
  | zero => exact (Classical.choose_spec (hgt 0)).1
  | succ k => exact (Classical.choose_spec (hgt (φ k))).1

private lemma exists_subseq_const_or_twoAdicCauchy (s' : ℕ → ℤ) :
    (∃ c : ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, s' (φ n) = c) ∨
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (∀ i j : ℕ, i ≠ j → s' (φ i) ≠ s' (φ j)) ∧
        ∀ k n : ℕ, k ≤ n → ((2 : ℤ) ^ k) ∣ (s' (φ n) - s' (φ k)) := by
  by_cases hconst : ∃ c : ℤ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n : ℕ, s' (φ n) = c
  · exact Or.inl hconst
  · refine Or.inr ?_
    have hfin : ∀ c : ℤ, ({n : ℕ | s' n = c} : Set ℕ).Finite := fun c ↦ by
      by_contra hinf
      obtain ⟨φ, hφ, hmem⟩ := exists_strictMono_mem_of_infinite hinf
      exact hconst ⟨c, φ, hφ, hmem⟩
    have hstep : ∀ (k : ℕ) (S : Set ℕ), S.Infinite →
        ∃ r : ℤ, ({n ∈ S | s' n % ((2 : ℤ) ^ (k + 1)) = r} : Set ℕ).Infinite := by
      intro k S hS
      let m : ℤ := (2 : ℤ) ^ (k + 1)
      have hm : 0 < m := pow_pos (by norm_num) _
      by_contra hall
      push Not at hall
      have hsub : S ⊆ ⋃ i ∈ Finset.Ico (0 : ℤ) m, {n ∈ S | s' n % m = i} := by
        intro n hn
        refine Set.mem_iUnion₂.mpr ⟨s' n % m, Finset.mem_Ico.mpr
          ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩, hn, rfl⟩
      exact hS ((Set.Finite.biUnion (Finset.finite_toSet _) fun i _ ↦ hall i).subset hsub)
    let chain : ℕ → {S : Set ℕ // S.Infinite} :=
      Nat.rec ⟨Set.univ, Set.infinite_univ⟩ fun k prev ↦
        ⟨{n ∈ prev.1 | s' n % ((2 : ℤ) ^ (k + 1)) = Classical.choose (hstep k prev.1 prev.2)},
         Classical.choose_spec (hstep k prev.1 prev.2)⟩
    have hchain_sub : ∀ k : ℕ, (chain (k + 1)).1 ⊆ (chain k).1 := fun _ _ hn ↦ hn.1
    have hchain_anti : ∀ {k n : ℕ}, k ≤ n → (chain n).1 ⊆ (chain k).1 := by
      intro k n hkn
      induction hkn with
      | refl => exact Subset.rfl
      | step _ ih => exact (hchain_sub _).trans ih
    have hchain_mod : ∀ (k : ℕ) {a b : ℕ}, a ∈ (chain (k + 1)).1 → b ∈ (chain (k + 1)).1 →
        ((2 : ℤ) ^ (k + 1)) ∣ (s' a - s' b) := by
      intro k a b ha hb
      have hmod : s' a % ((2 : ℤ) ^ (k + 1)) = s' b % ((2 : ℤ) ^ (k + 1)) := ha.2.trans hb.2.symm
      exact Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, hmod, sub_self, Int.zero_emod])
    let stepFn : (k : ℕ) → (Fin (k + 1) → ℕ) → (Fin (k + 2) → ℕ) := fun k prev ↦ by
      let avoided : Finset ℕ :=
        ((Finset.univ : Finset (Fin (k + 1))).biUnion fun i ↦ (hfin (s' (prev i))).toFinset) ∪
          Finset.Iic (prev ⟨k, Nat.lt_succ_self k⟩)
      have hdiff : ((chain (k + 1)).1 \ (avoided : Set ℕ)).Nonempty :=
        ((chain (k + 1)).2.sdiff (Finset.finite_toSet avoided)).nonempty
      exact Fin.snoc prev (Classical.choose hdiff)
    have hstepFn_spec : ∀ (k : ℕ) (prev : Fin (k + 1) → ℕ),
        stepFn k prev ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ∈ (chain (k + 1)).1 ∧
        prev ⟨k, Nat.lt_succ_self k⟩ < stepFn k prev ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ ∧
        ∀ i : Fin (k + 1), s' (stepFn k prev ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) ≠ s' (prev i) := by
      intro k prev
      let avoided : Finset ℕ :=
        ((Finset.univ : Finset (Fin (k + 1))).biUnion fun i ↦ (hfin (s' (prev i))).toFinset) ∪
          Finset.Iic (prev ⟨k, Nat.lt_succ_self k⟩)
      have hdiff : ((chain (k + 1)).1 \ (avoided : Set ℕ)).Nonempty :=
        ((chain (k + 1)).2.sdiff (Finset.finite_toSet avoided)).nonempty
      have hmem := Classical.choose_spec hdiff
      have hval : stepFn k prev ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = Classical.choose hdiff :=
        Fin.snoc_last _ _
      rw [hval]
      refine ⟨hmem.1, ?_, fun i heq ↦ hmem.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ ?_))⟩
      · have hnot : ¬ Classical.choose hdiff ≤ prev ⟨k, Nat.lt_succ_self k⟩ := fun hle ↦
          hmem.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_Iic.mpr hle)))
        omega
      · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hfin _).mem_toFinset.mpr heq⟩
    let pref : (k : ℕ) → (Fin (k + 1) → ℕ) :=
      Nat.rec (fun _ ↦ Classical.choose (chain 0).2.nonempty) stepFn
    have hpref_coh : ∀ (k n : ℕ) (hkn : k ≤ n) (i : Fin (k + 1)),
        pref n ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2) hkn)⟩ = pref k i := by
      intro k n hkn
      induction hkn with
      | refl => intro i; rfl
      | @step m hle ih =>
        intro i
        have hcast : (⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2)
            (Nat.le_succ_of_le hle))⟩ : Fin (m + 2)) =
            Fin.castSucc ⟨i.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt_succ i.2) hle)⟩ := by
          ext; rfl
        change stepFn m (pref m) ⟨i.1, _⟩ = pref k i
        rw [hcast]
        simp only [stepFn, Fin.snoc_castSucc]
        exact ih i
    let φ : ℕ → ℕ := fun n ↦ pref n ⟨n, Nat.lt_succ_self n⟩
    have hφ_mem : ∀ n : ℕ, φ n ∈ (chain n).1 := by
      intro n
      cases n with
      | zero => exact Classical.choose_spec (chain 0).2.nonempty
      | succ k => exact (hstepFn_spec k (pref k)).1
    have hφ_mono : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun k ↦ ?_
      exact (hstepFn_spec k (pref k)).2.1
    have hφ_inj : ∀ i j : ℕ, i ≠ j → s' (φ i) ≠ s' (φ j) := by
      suffices hlt : ∀ i j : ℕ, i < j → s' (φ j) ≠ s' (φ i) by
        intro i j hij
        rcases lt_or_gt_of_ne hij with h1 | h2
        · exact (hlt i j h1).symm
        · exact hlt j i h2
      intro i j hij
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
      have hidx : pref (i + m + 1) ⟨i, Nat.lt_succ_of_le (by omega)⟩ = φ i :=
        hpref_coh i (i + m + 1) (by omega) ⟨i, Nat.lt_succ_self i⟩
      have hcast : (⟨i, Nat.lt_succ_of_le (by omega)⟩ : Fin (i + m + 2)) =
          Fin.castSucc ⟨i, by omega⟩ := by
        ext; rfl
      have hstep_eq : pref (i + m + 1) ⟨i, Nat.lt_succ_of_le (by omega)⟩ =
          pref (i + m) ⟨i, by omega⟩ := by
        change stepFn (i + m) (pref (i + m)) ⟨i, _⟩ = _
        rw [hcast]
        simp only [stepFn, Fin.snoc_castSucc]
      rw [← hidx, hstep_eq]
      exact (hstepFn_spec (i + m) (pref (i + m))).2.2 ⟨i, by omega⟩
    refine ⟨φ, hφ_mono, hφ_inj, fun k n hkn ↦ ?_⟩
    cases k with
    | zero => simp
    | succ k' =>
      exact hchain_mod k' (hchain_anti hkn (hφ_mem n)) (hφ_mem (k' + 1))

private lemma isZAlmostAutomorphic_dyadicProfile (prof : ℕ → ℝ → ℝ)
    (hpc : IsPiecewiseContinuousZ fun t : ℝ ↦
      if ⌊t⌋ = 0 then 0 else prof (twoVal ⌊t⌋) (t - (⌊t⌋ : ℝ)))
    (hvan : ∀ u ∈ Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K, prof k u = 0) :
    IsZAlmostAutomorphic fun t : ℝ ↦
      if ⌊t⌋ = 0 then 0 else prof (twoVal ⌊t⌋) (t - (⌊t⌋ : ℝ)) := by
  classical
  let f : ℝ → ℝ := fun t ↦ if ⌊t⌋ = 0 then 0 else prof (twoVal ⌊t⌋) (t - (⌊t⌋ : ℝ))
  change IsZAlmostAutomorphic f
  refine isZAlmostAutomorphic_iff.mpr ⟨hpc, fun s' ↦ ?_⟩
  rcases exists_subseq_const_or_twoAdicCauchy s' with ⟨c, φ, hφ, hc⟩ | ⟨φ, hφ, hinj, hcauchy⟩
  · refine ⟨φ, hφ, fun t ↦ f (t + c), fun t ↦ ?_⟩
    exact ⟨tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by simp [hc n]),
      tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by simp [hc n])⟩
  · let s : ℕ → ℤ := fun n ↦ s' (φ n)
    let P : ℝ → Prop := fun t ↦ ∃ K : ℕ, ¬ (((2 : ℤ) ^ K) ∣ (⌊t⌋ + s K))
    let ftilde : ℝ → ℝ := fun t ↦
      if h : P t then prof (twoVal (⌊t⌋ + s (Classical.choose h))) (t - (⌊t⌋ : ℝ)) else 0
    refine ⟨φ, hφ, ftilde, fun t ↦ ?_⟩
    change Tendsto (fun n ↦ f (t + (s n : ℝ))) atTop (𝓝 (ftilde t)) ∧
      Tendsto (fun n ↦ ftilde (t - (s n : ℝ))) atTop (𝓝 (f t))
    set m : ℤ := ⌊t⌋
    set u : ℝ := t - (m : ℝ)
    have hu_mem : u ∈ Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
    obtain ⟨V₀, hV₀⟩ := hvan u hu_mem
    have hN₀ : ∃ N₀ : ℕ, ∀ n ≥ N₀, m + s n ≠ 0 := by
      by_cases hex : ∃ n₀ : ℕ, m + s n₀ = 0
      · obtain ⟨n₀, hn₀⟩ := hex
        refine ⟨n₀ + 1, fun n hn hzero ↦ ?_⟩
        have hseq : s n = s n₀ := by linarith
        exact hinj n n₀ (by omega) hseq
      · push Not at hex
        exact ⟨0, fun n _ ↦ hex n⟩
    obtain ⟨N₀, hN₀⟩ := hN₀
    refine ⟨?_, ?_⟩
    · by_cases hPt : P t
      · let K := Classical.choose hPt
        have hK : ¬ (((2 : ℤ) ^ K) ∣ (m + s K)) := Classical.choose_spec hPt
        have hval_lt : twoVal (m + s K) < K := twoVal_lt_of_not_pow_dvd hK
        have hmK_ne : m + s K ≠ 0 := by
          intro hzero
          rw [hzero] at hK
          exact hK (dvd_zero _)
        have hft : ftilde t = prof (twoVal (m + s K)) u := dite_eq_left hPt
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N₀ K, fun n hn ↦ ?_⟩)
        have hne : m + s n ≠ 0 := hN₀ n ((le_max_left _ _).trans hn)
        have hdvdK : ((2 : ℤ) ^ K) ∣ (s n - s K) := hcauchy K n ((le_max_right _ _).trans hn)
        have hdvd1 : ((2 : ℤ) ^ (twoVal (m + s K) + 1)) ∣ (s n - s K) :=
          (pow_dvd_pow (2 : ℤ) (by omega)).trans hdvdK
        have hsum : (m + s K) + (s n - s K) = m + s n := by ring
        have hval_eq : twoVal (m + s n) = twoVal (m + s K) := by
          have h := (twoVal_add_of_pow_dvd hmK_ne hdvd1).2
          rwa [hsum] at h
        have hfl : ⌊t + (s n : ℝ)⌋ = m + s n := Int.floor_add_intCast t (s n)
        have hfrac : t + (s n : ℝ) - ((m + s n : ℤ) : ℝ) = u := by push_cast; ring
        dsimp only [f]
        rw [hfl, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hfrac, hval_eq, hft]
      · have hft : ftilde t = 0 := dite_eq_right (fun h ↦ absurd h hPt)
        have hallK : ∀ K : ℕ, ((2 : ℤ) ^ K) ∣ (m + s K) := by
          intro K
          by_contra hndvd
          exact hPt ⟨K, hndvd⟩
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨max N₀ V₀, fun n hn ↦ ?_⟩)
        have hne : m + s n ≠ 0 := hN₀ n ((le_max_left _ _).trans hn)
        have hnV : V₀ ≤ n := (le_max_right _ _).trans hn
        have hdvdV : ((2 : ℤ) ^ V₀) ∣ (m + s n) := by
          have h1 : ((2 : ℤ) ^ V₀) ∣ (m + s V₀) := hallK V₀
          have h2 : ((2 : ℤ) ^ V₀) ∣ (s n - s V₀) := hcauchy V₀ n hnV
          simpa using dvd_add h1 h2
        have hval_ge : V₀ ≤ twoVal (m + s n) := le_twoVal_of_pow_dvd hne hdvdV
        have hfl : ⌊t + (s n : ℝ)⌋ = m + s n := Int.floor_add_intCast t (s n)
        have hfrac : t + (s n : ℝ) - ((m + s n : ℤ) : ℝ) = u := by push_cast; ring
        dsimp only [f]
        rw [hfl, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), hfrac, hV₀ _ hval_ge, hft]
    · by_cases hm : m = 0
      · have hft0 : f t = 0 := by
          dsimp only [f]
          exact ite_eq_left_iff.mpr (fun h ↦ absurd hm h)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨V₀, fun n hn ↦ ?_⟩)
        have hfl : ⌊t - (s n : ℝ)⌋ = -s n := by
          rw [Int.floor_sub_intCast, show ⌊t⌋ = 0 from hm, zero_sub]
        have hfrac : t - (s n : ℝ) - ((-s n : ℤ) : ℝ) = u := by
          have htu : t = u := by dsimp [u]; rw [hm, Int.cast_zero, sub_zero]
          push_cast; linarith
        by_cases hPn : P (t - (s n : ℝ))
        · dsimp only
          rw [hft0]
          dsimp only [ftilde]
          rw [dite_eq_left hPn]
          generalize hK_def : Classical.choose hPn = K
          simp only [hfl, hfrac]
          have hK : ¬ (((2 : ℤ) ^ K) ∣ (-s n + s K)) := by
            have hspec := Classical.choose_spec hPn
            rw [hK_def, hfl] at hspec
            exact hspec
          have hKn : n < K := by
            by_contra hle
            push Not at hle
            have hdvd : ((2 : ℤ) ^ K) ∣ (-s n + s K) := by
              simpa [neg_add_eq_sub] using (hcauchy K n hle).neg_right
            exact hK hdvd
          have hdvd_n : ((2 : ℤ) ^ n) ∣ (-s n + s K) := by
            simpa [neg_add_eq_sub] using hcauchy n K hKn.le
          have hne_diff : -s n + s K ≠ 0 := by
            intro hzero
            rw [hzero] at hK
            exact hK (dvd_zero _)
          have hval_ge : V₀ ≤ twoVal (-s n + s K) :=
            hn.trans (le_twoVal_of_pow_dvd hne_diff hdvd_n)
          rw [hV₀ _ hval_ge]
        · have hval : ftilde (t - (s n : ℝ)) = 0 := by
            dsimp only [ftilde]
            exact dite_eq_right (fun h ↦ absurd h hPn)
          dsimp only
          rw [hval, hft0]
      · have hftm : f t = prof (twoVal m) u := by
          dsimp only [f]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h hm)
        let k₀ := twoVal m
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀ + 1, fun n hn ↦ ?_⟩)
        have hfl : ⌊t - (s n : ℝ)⌋ = m - s n := Int.floor_sub_intCast t (s n)
        have hfrac : t - (s n : ℝ) - ((m - s n : ℤ) : ℝ) = u := by push_cast; ring
        have hPn : P (t - (s n : ℝ)) := by
          refine ⟨k₀ + 1, fun hdvd ↦ ?_⟩
          rw [hfl] at hdvd
          have hdvd_s : ((2 : ℤ) ^ (k₀ + 1)) ∣ (s (k₀ + 1) - s n) := by
            simpa using (hcauchy (k₀ + 1) n hn).neg_right
          have hm_dvd : ((2 : ℤ) ^ (k₀ + 1)) ∣ m := by
            have hsum : (m - s n + s (k₀ + 1)) - (s (k₀ + 1) - s n) = m := by ring
            rw [← hsum]
            exact dvd_sub hdvd hdvd_s
          exact not_pow_twoVal_succ_dvd hm hm_dvd
        dsimp only
        dsimp only [ftilde]
        rw [dite_eq_left hPn]
        generalize hK_def : Classical.choose hPn = K
        simp only [hfl, hfrac]
        have hK : ¬ (((2 : ℤ) ^ K) ∣ (m - s n + s K)) := by
          have hspec := Classical.choose_spec hPn
          rw [hK_def, hfl] at hspec
          exact hspec
        have hk0K : k₀ + 1 ≤ K := by
          by_contra hlt
          push Not at hlt
          have hKm : ((2 : ℤ) ^ K) ∣ m :=
            (pow_dvd_pow (2 : ℤ) (by omega : K ≤ k₀)).trans (pow_twoVal_dvd m)
          have hKs : ((2 : ℤ) ^ K) ∣ (s K - s n) := by
            rcases le_or_gt K n with hKn | hnK
            · simpa using (hcauchy K n hKn).neg_right
            · exact (pow_dvd_pow (2 : ℤ) (by omega : K ≤ n)).trans (hcauchy n K hnK.le)
          have hsum : m + (s K - s n) = m - s n + s K := by ring
          exact hK (hsum ▸ dvd_add hKm hKs)
        have hKs : ((2 : ℤ) ^ (k₀ + 1)) ∣ (s K - s n) := by
          rcases le_or_gt K n with hKn | hnK
          · exact (pow_dvd_pow (2 : ℤ) hk0K).trans (by simpa using (hcauchy K n hKn).neg_right)
          · exact (pow_dvd_pow (2 : ℤ) hn).trans (hcauchy n K hnK.le)
        have hsum : m + (s K - s n) = m - s n + s K := by ring
        have hval_eq : twoVal (m - s n + s K) = k₀ := by
          have h := (twoVal_add_of_pow_dvd hm hKs).2
          rwa [hsum] at h
        rw [hval_eq, hftm]

end TwoAdicHelpers

/-! ### Erratum 1: Unbounded and Unbounded-Jump Functions in Raw $\mathbb{Z}AA$ -/

section RawZAACounterexamples

/-- Dyadic tent spike of height `2 ^ k` supported inside
`[1 / 2 + 2 ^ (-k - 3), 1 / 2 + 3 * 2 ^ (-k - 3)]`. -/
noncomputable def dyadicSpike (k : ℕ) (u : ℝ) : ℝ :=
  max 0 ((2 : ℝ) ^ k * (1 - (2 : ℝ) ^ (k + 3) * |u - (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))|))

theorem dyadicSpike_def (k : ℕ) (u : ℝ) :
    dyadicSpike k u =
      max 0 ((2 : ℝ) ^ k * (1 - (2 : ℝ) ^ (k + 3) * |u - (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))|)) := by
  rfl

private lemma continuous_dyadicSpike (k : ℕ) : Continuous (dyadicSpike k) := by
  unfold dyadicSpike
  fun_prop

private lemma dyadicSpike_peak (k : ℕ) :
    dyadicSpike k (1 / 2 + (1 / 2 : ℝ) ^ (k + 2)) = (2 : ℝ) ^ k := by
  simp only [dyadicSpike, sub_self, abs_zero, mul_zero, sub_zero, mul_one]
  exact max_eq_right (by positivity)

private lemma dyadicSpike_eq_zero_of_le_half (k : ℕ) {u : ℝ} (hu : u ≤ 1 / 2) :
    dyadicSpike k u = 0 := by
  rw [dyadicSpike_def, max_eq_left_iff]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
  have habs : (1 / 2 : ℝ) ^ (k + 2) ≤ |u - (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))| := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hmul : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 3) * |u - (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))| := by
    calc (2 : ℝ) = (2 : ℝ) ^ (k + 3) * (1 / 2 : ℝ) ^ (k + 2) := by
          rw [one_div, inv_pow, pow_succ', mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ (2 : ℝ) ^ (k + 3) * |u - (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))| :=
          mul_le_mul_of_nonneg_left habs (by positivity)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

private lemma dyadicSpike_zero (k : ℕ) : dyadicSpike k 0 = 0 :=
  dyadicSpike_eq_zero_of_le_half k (by norm_num)

private lemma dyadicSpike_one (k : ℕ) : dyadicSpike k 1 = 0 := by
  rw [dyadicSpike_def, max_eq_left_iff]
  have hpow : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
    calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have habs : (1 / 4 : ℝ) ≤ |1 - (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hmul : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 3) * |1 - (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))| := by
    calc (2 : ℝ) ≤ (2 : ℝ) ^ (k + 3) * (1 / 4 : ℝ) := by
          have hpow8 : (8 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
            calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
              _ ≤ (2 : ℝ) ^ (k + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
      _ ≤ (2 : ℝ) ^ (k + 3) * |1 - (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))| :=
          mul_le_mul_of_nonneg_left habs (by positivity)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

private lemma exists_nat_forall_dyadicSpike_eq_zero (u : ℝ) :
    ∃ K : ℕ, ∀ k ≥ K, dyadicSpike k u = 0 := by
  by_cases hu : u ≤ 1 / 2
  · exact ⟨0, fun k _ ↦ dyadicSpike_eq_zero_of_le_half k hu⟩
  · push Not at hu
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hu) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [dyadicSpike_def, max_eq_left_iff]
    have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have hpow_step : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow_k1 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have habs : (1 / 2 : ℝ) ^ (k + 1) ≤ |u - (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hmul : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 3) * |u - (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))| := by
      calc (4 : ℝ) = (2 : ℝ) ^ (k + 3) * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [one_div, inv_pow, show k + 3 = (k + 1) + 2 by omega, pow_add]
            ring_nf
            rw [inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
        _ ≤ (2 : ℝ) ^ (k + 3) * |u - (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))| :=
            mul_le_mul_of_nonneg_left habs (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- Continuous unbounded `ℤ`-almost automorphic function `ℝ → ℝ` built from 2-adic spikes,
disproving boundedness of `ℤAA(ℝ; ℝ)` (Theorem `finalthm(3)`). -/
noncomputable def dyadicSpikeFn (t : ℝ) : ℝ :=
  if ⌊t⌋ = 0 then 0 else dyadicSpike (padicValNat 2 ⌊t⌋.natAbs) (t - (⌊t⌋ : ℝ))

theorem dyadicSpikeFn_def (t : ℝ) :
    dyadicSpikeFn t =
      if ⌊t⌋ = 0 then 0 else dyadicSpike (padicValNat 2 ⌊t⌋.natAbs) (t - (⌊t⌋ : ℝ)) := by
  rfl

private lemma dyadicSpikeFn_eq_on_Icc (n : ℤ) :
    EqOn dyadicSpikeFn
      (fun t : ℝ ↦ if n = 0 then 0 else dyadicSpike (twoVal n) (t - (n : ℝ)))
      (Icc (n : ℝ) ((n : ℝ) + 1)) := by
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩
    simp [dyadicSpikeFn, twoVal, hfl]
  · have hfl : ⌊(n : ℝ) + 1⌋ = n + 1 := by
      rw [← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
    have hleft : dyadicSpikeFn ((n : ℝ) + 1) = 0 := by
      rw [dyadicSpikeFn_def, hfl]
      split_ifs with h0
      · rfl
      · have hsub : ((n : ℝ) + 1) - ((n + 1 : ℤ) : ℝ) = 0 := by push_cast; ring
        rw [hsub, dyadicSpike_zero]
    have hright :
        (if n = 0 then (0 : ℝ) else dyadicSpike (twoVal n) (((n : ℝ) + 1) - (n : ℝ))) = 0 := by
      split_ifs with h0
      · rfl
      · have hsub : ((n : ℝ) + 1) - (n : ℝ) = 1 := by ring
        rw [hsub, dyadicSpike_one]
    exact hleft.trans hright.symm

/-- `dyadicSpikeFn` is continuous on all of `ℝ`. -/
theorem continuous_dyadicSpikeFn : Continuous dyadicSpikeFn := by
  rw [continuous_iff_continuousAt]
  intro t
  let n : ℤ := ⌊t⌋
  have hcont_piece : ∀ m : ℤ, ContinuousOn dyadicSpikeFn (Icc (m : ℝ) ((m : ℝ) + 1)) := by
    intro m
    refine ContinuousOn.congr ?_ (dyadicSpikeFn_eq_on_Icc m)
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]; exact continuousOn_const
    · simp only [hm, ↓reduceIte]
      exact ((continuous_dyadicSpike (twoVal m)).comp
        (continuous_id.sub continuous_const)).continuousOn
  have hunion : ContinuousOn dyadicSpikeFn
      (Icc ((n - 1 : ℤ) : ℝ) (((n - 1 : ℤ) : ℝ) + 1) ∪ Icc (n : ℝ) ((n : ℝ) + 1)) :=
    (hcont_piece (n - 1)).union_of_isClosed (hcont_piece n) isClosed_Icc isClosed_Icc
  have hsub : Ioo ((n : ℝ) - 1) ((n : ℝ) + 1) ⊆
      Icc ((n - 1 : ℤ) : ℝ) (((n - 1 : ℤ) : ℝ) + 1) ∪ Icc (n : ℝ) ((n : ℝ) + 1) := by
    intro x hx
    rcases le_or_gt x (n : ℝ) with hle | hgt
    · exact Or.inl ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩
    · exact Or.inr ⟨hgt.le, hx.2.le⟩
  have hmem : Ioo ((n : ℝ) - 1) ((n : ℝ) + 1) ∈ 𝓝 t :=
    Ioo_mem_nhds (by linarith [Int.floor_le t]) (Int.lt_floor_add_one t)
  exact (hunion.mono hsub).continuousAt hmem

/-- `dyadicSpikeFn` belongs to `ℤAA(ℝ; ℝ)`. -/
theorem isZAlmostAutomorphic_dyadicSpikeFn : IsZAlmostAutomorphic dyadicSpikeFn :=
  isZAlmostAutomorphic_dyadicProfile dyadicSpike
    (isPiecewiseContinuousZ_of_continuous continuous_dyadicSpikeFn)
    fun u _ ↦ exists_nat_forall_dyadicSpike_eq_zero u

/-- The range of `dyadicSpikeFn` is not bounded above. -/
theorem not_bddAbove_range_dyadicSpikeFn : ¬ BddAbove (Set.range dyadicSpikeFn) := by
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt M
  let t : ℝ := (((2 : ℤ) ^ k : ℤ) : ℝ) + (1 / 2 + (1 / 2 : ℝ) ^ (k + 2))
  have hpos_frac : (0 : ℝ) ≤ 1 / 2 + (1 / 2 : ℝ) ^ (k + 2) := by positivity
  have hlt_frac : 1 / 2 + (1 / 2 : ℝ) ^ (k + 2) < 1 := by
    have : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
      calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 4 := by norm_num
    linarith
  have hfl : ⌊t⌋ = (2 : ℤ) ^ k :=
    Int.floor_eq_iff.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  have hne : ((2 : ℤ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  have hval : dyadicSpikeFn t = (2 : ℝ) ^ k := by
    rw [dyadicSpikeFn_def, hfl, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    change dyadicSpike (twoVal ((2 : ℤ) ^ k)) (t - (((2 : ℤ) ^ k : ℤ) : ℝ)) = (2 : ℝ) ^ k
    rw [twoVal_two_pow]
    have hsub : t - (((2 : ℤ) ^ k : ℤ) : ℝ) = 1 / 2 + (1 / 2 : ℝ) ^ (k + 2) := by
      dsimp [t]; ring
    rw [hsub, dyadicSpike_peak]
  have hle : (2 : ℝ) ^ k ≤ M := hval ▸ hM ⟨t, rfl⟩
  have hnat_lt : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_two_pow_self
  linarith

/-- `dyadicSpikeFn` is not globally bounded on `ℝ`. -/
theorem not_isBounded_range_dyadicSpikeFn : ¬ Bornology.IsBounded (Set.range dyadicSpikeFn) := by
  intro hbdd
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  refine not_bddAbove_range_dyadicSpikeFn ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (le_abs_self _).trans (hM _ ⟨t, rfl⟩)

/-- Counterexample to Theorem `finalthm(3)`: there exists a continuous `ℤ`-almost automorphic
function `ℝ → ℝ` that is not globally bounded. -/
theorem unbounded_raw_zaa_counterexample :
    ∃ f : ℝ → ℝ, Continuous f ∧ IsZAlmostAutomorphic f ∧ ¬ Bornology.IsBounded (Set.range f) :=
  ⟨dyadicSpikeFn, continuous_dyadicSpikeFn, isZAlmostAutomorphic_dyadicSpikeFn,
    not_isBounded_range_dyadicSpikeFn⟩

/-- Dyadic ramp on `[0, 1)` vanishing on `[0, 1 - 2 ^ (-k - 1)]` and reaching height `2 ^ k`
at `1`. -/
noncomputable def dyadicRamp (k : ℕ) (u : ℝ) : ℝ :=
  max 0 ((2 : ℝ) ^ k * (1 - (2 : ℝ) ^ (k + 1) * (1 - u)))

theorem dyadicRamp_def (k : ℕ) (u : ℝ) :
    dyadicRamp k u = max 0 ((2 : ℝ) ^ k * (1 - (2 : ℝ) ^ (k + 1) * (1 - u))) := by
  rfl

private lemma continuous_dyadicRamp (k : ℕ) : Continuous (dyadicRamp k) := by
  unfold dyadicRamp
  fun_prop

private lemma dyadicRamp_zero (k : ℕ) : dyadicRamp k 0 = 0 := by
  rw [dyadicRamp_def, max_eq_left_iff]
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

private lemma dyadicRamp_one (k : ℕ) : dyadicRamp k 1 = (2 : ℝ) ^ k := by
  simp only [dyadicRamp, sub_self, mul_zero, sub_zero, mul_one]
  exact max_eq_right (by positivity)

private lemma exists_nat_forall_dyadicRamp_eq_zero {u : ℝ} (hu : u < 1) :
    ∃ K : ℕ, ∀ k ≥ K, dyadicRamp k u = 0 := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hu) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨K, fun k hk ↦ ?_⟩
  rw [dyadicRamp_def, max_eq_left_iff]
  have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hmul : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (1 - u) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ k := by
          rw [one_div, inv_pow, pow_succ', mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ (2 : ℝ) ^ (k + 1) * (1 - u) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-- Piecewise continuous `ℤ`-almost automorphic function `ℝ → ℝ` with unbounded jumps at integers,
disproving Lemma `jump` and Theorem `finalthm(3)`. -/
noncomputable def dyadicJumpFn (t : ℝ) : ℝ :=
  if ⌊t⌋ = 0 then 0 else dyadicRamp (padicValNat 2 ⌊t⌋.natAbs) (t - (⌊t⌋ : ℝ))

theorem dyadicJumpFn_def (t : ℝ) :
    dyadicJumpFn t =
      if ⌊t⌋ = 0 then 0 else dyadicRamp (padicValNat 2 ⌊t⌋.natAbs) (t - (⌊t⌋ : ℝ)) := by
  rfl

private lemma isPiecewiseContinuousZ_dyadicJumpFn : IsPiecewiseContinuousZ dyadicJumpFn := by
  rw [isPiecewiseContinuousZ_iff]
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · by_cases hn : n = 0
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun t ht ↦ ?_
      have hfl : ⌊t⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa [hn] using ht.1, by simpa [hn] using ht.2⟩
      simp [dyadicJumpFn, hfl]
    · have hcont : ContinuousOn (fun t : ℝ ↦ dyadicRamp (twoVal n) (t - (n : ℝ)))
          (Ico (n : ℝ) ((n : ℝ) + 1)) :=
        ((continuous_dyadicRamp (twoVal n)).comp (continuous_id.sub continuous_const)).continuousOn
      refine hcont.congr fun t ht ↦ ?_
      have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨ht.1, ht.2⟩
      simp [dyadicJumpFn, twoVal, hfl, hn]
  · let m : ℤ := n - 1
    refine ⟨if m = 0 then 0 else (2 : ℝ) ^ twoVal m, ?_⟩
    have hcont : ContinuousAt (fun t : ℝ ↦
        if m = 0 then (0 : ℝ) else dyadicRamp (twoVal m) (t - (m : ℝ))) (n : ℝ) := by
      by_cases hm : m = 0
      · simp only [hm, ↓reduceIte]; exact continuousAt_const
      · simp only [hm, ↓reduceIte]
        exact ((continuous_dyadicRamp (twoVal m)).comp
          (continuous_id.sub continuous_const)).continuousAt
    have hlim_val : (if m = 0 then (0 : ℝ) else dyadicRamp (twoVal m) ((n : ℝ) - (m : ℝ))) =
        if m = 0 then 0 else (2 : ℝ) ^ twoVal m := by
      split_ifs with hm
      · rfl
      · have hsub : (n : ℝ) - (m : ℝ) = 1 := by dsimp [m]; push_cast; ring
        rw [hsub, dyadicRamp_one]
    rw [← hlim_val]
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    refine Eventually.mono (Ico_mem_nhdsLT (by linarith : (n : ℝ) - 1 < (n : ℝ))) fun t ht ↦ ?_
    have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr
      ⟨by dsimp [m]; push_cast; exact ht.1, by dsimp [m]; push_cast; linarith [ht.2]⟩
    simp [dyadicJumpFn, twoVal, hfl]

/-- `dyadicJumpFn` belongs to `ℤAA(ℝ; ℝ)`. -/
theorem isZAlmostAutomorphic_dyadicJumpFn : IsZAlmostAutomorphic dyadicJumpFn :=
  isZAlmostAutomorphic_dyadicProfile dyadicRamp isPiecewiseContinuousZ_dyadicJumpFn
    fun _ hu ↦ exists_nat_forall_dyadicRamp_eq_zero hu.2

/-- At `n = 2 ^ k + 1`, the left-hand limit of `dyadicJumpFn` equals `2 ^ k`. -/
theorem leftLimit_dyadicJumpFn_two_pow_add_one (k : ℕ) :
    leftLimit dyadicJumpFn ((2 : ℤ) ^ k + 1) = (2 : ℝ) ^ k := by
  let m : ℤ := (2 : ℤ) ^ k
  have hm : m ≠ 0 := pow_ne_zero k (by norm_num)
  have hcont : ContinuousAt (fun t : ℝ ↦ dyadicRamp k (t - (m : ℝ))) (((m + 1 : ℤ) : ℝ)) :=
    ((continuous_dyadicRamp k).comp (continuous_id.sub continuous_const)).continuousAt
  have hval : dyadicRamp k (((m + 1 : ℤ) : ℝ) - (m : ℝ)) = (2 : ℝ) ^ k := by
    have hsub : ((m + 1 : ℤ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
    rw [hsub, dyadicRamp_one]
  rw [← hval]
  refine leftLimit_eq_of_tendsto ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  have hlt : ((m + 1 : ℤ) : ℝ) - 1 < ((m + 1 : ℤ) : ℝ) := by push_cast; linarith
  refine Eventually.mono (Ico_mem_nhdsLT hlt) fun t ht ↦ ?_
  have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr
    ⟨by push_cast at ht ⊢; linarith [ht.1], by push_cast at ht ⊢; linarith [ht.2]⟩
  rw [dyadicJumpFn_def, hfl, ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
  change dyadicRamp k (t - (m : ℝ)) = dyadicRamp (twoVal m) (t - (m : ℝ))
  rw [show twoVal m = k from twoVal_two_pow k]

/-- At `n = 2 ^ k + 1`, `dyadicJumpFn` vanishes. -/
theorem dyadicJumpFn_two_pow_add_one (k : ℕ) :
    dyadicJumpFn ((2 : ℤ) ^ k + 1) = 0 := by
  rw [dyadicJumpFn_def]
  have hcast : ((2 : ℤ) : ℝ) ^ k + 1 = (((2 : ℤ) ^ k + 1 : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, Int.floor_intCast]
  split_ifs with h0
  · rfl
  · rw [sub_self, dyadicRamp_zero]

/-- The integer jumps `‖dyadicJumpFn n - leftLimit dyadicJumpFn n‖` are not bounded above. -/
theorem not_bddAbove_norm_jump_dyadicJumpFn :
    ¬ BddAbove (Set.range fun n : ℤ ↦ ‖dyadicJumpFn n - leftLimit dyadicJumpFn n‖) := by
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hjump : ‖dyadicJumpFn ((2 : ℤ) ^ k + 1) - leftLimit dyadicJumpFn ((2 : ℤ) ^ k + 1)‖ =
      (2 : ℝ) ^ k := by
    rw [dyadicJumpFn_two_pow_add_one k, leftLimit_dyadicJumpFn_two_pow_add_one k, zero_sub,
      norm_neg, Real.norm_of_nonneg (by positivity)]
  have hle : (2 : ℝ) ^ k ≤ M := by
    have hmem := hM ⟨(2 : ℤ) ^ k + 1, rfl⟩
    dsimp only at hmem
    push_cast at hmem hjump
    linarith
  have hnat_lt : (k : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.lt_two_pow_self
  linarith

/-- Counterexample to Lemma `jump` and Theorem `finalthm(3)`: there exists a piecewise continuous
`ℤ`-almost automorphic function `ℝ → ℝ` with unbounded integer discontinuity jumps (and hence
unbounded range). -/
theorem unbounded_jump_raw_zaa_counterexample :
    ∃ f : ℝ → ℝ, IsZAlmostAutomorphic f ∧
      ¬ BddAbove (Set.range fun n : ℤ ↦ ‖f n - leftLimit f n‖) ∧
      ¬ Bornology.IsBounded (Set.range f) := by
  refine ⟨dyadicJumpFn, isZAlmostAutomorphic_dyadicJumpFn, not_bddAbove_norm_jump_dyadicJumpFn, ?_⟩
  intro hbdd
  exact not_bddAbove_norm_jump_dyadicJumpFn
    (IsBoundedZAlmostAutomorphic.bddAbove_norm_jump
      (isBoundedZAlmostAutomorphic_iff.mpr ⟨isZAlmostAutomorphic_dyadicJumpFn, hbdd⟩))

end RawZAACounterexamples

/-! ### Erratum 2: Transposed Arguments in the DEPCA Lipschitz Condition -/

section TransposedLipschitz

/-- Counterexample to the transposed Lipschitz condition
`‖f(t, x, y) - f(t, z, w)‖ ≤ L_f (‖x - y‖ + ‖z - w‖)`: the projection `f(t, x, y) = x` is
`1`-Lipschitz in `(x, y)` with respect to `‖x - z‖ + ‖y - w‖`, yet violates the transposed
inequality for every `L_f : ℝ` at `(x, y, z, w) = (0, 0, 1, 1)`. -/
theorem transposed_lipschitz_counterexample :
    ∃ f : ℝ → ℂ → ℂ → ℂ,
      (∀ t : ℝ, ∀ x y z w : ℂ, ‖f t x y - f t z w‖ ≤ 1 * (‖x - z‖ + ‖y - w‖)) ∧
      ∀ L_f : ℝ, ∃ t : ℝ, ∃ x y z w : ℂ,
        L_f * (‖x - y‖ + ‖z - w‖) < ‖f t x y - f t z w‖ := by
  refine ⟨fun _ x _ ↦ x, fun _ x y z w ↦ ?_, fun L_f ↦ ⟨0, 0, 0, 1, 1, ?_⟩⟩
  · simp only [one_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · simp

end TransposedLipschitz

end Papers.arxiv_2406_08088
