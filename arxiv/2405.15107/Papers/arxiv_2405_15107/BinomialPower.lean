module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuetian Luo, Rina Foygel Barber, "Is
   Algorithmic Stability Testable? A Unified Framework under Computational Constraints",
   arXiv:2405.15107 (v1), https://arxiv.org/abs/2405.15107. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15107.BinomialTest
public import TauCeti.Probability.Distributions.Binomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Binomial.StochasticOrder

/-!
# Validity and Power of the Sample-Splitting Binomial Test

Distribution theory, assumption-free validity, and exact power calculation for
$\widehat{T}_{\mathrm{Binom}}$ in Yuetian Luo and Rina Foygel Barber,
*Is Algorithmic Stability Testable? A Unified Framework under Computational Constraints*
(`arXiv:2405.15107v1`):
1. `hasLaw_binomCount`: proves that under `testMeasure P N_ℓ N_u`, the exceedance statistic
   `binomCount` follows $\mathrm{Bin}(K, \delta^*_\epsilon)$ independently of the final decision
   seed $\zeta$.
2. `binomBlackBoxTest_testPower_eq`, `binomBlackBoxTest_isAssumpFreeValid`, and `prop_test_power`:
   exact rejection probability formula, assumption-free validity at level $\alpha$ via binomial
   stochastic dominance, and exact power $\alpha ((1 - \delta^*_\epsilon) / (1 - \delta))^K$ when
   $K \ge 1$ and $\delta < 1 - \alpha^{1/K}$.

## Main declarations

- `hasLaw_binomCount`, `binomBlackBoxTest_testPower_eq`,
  `binomBlackBoxTest_isAssumpFreeValid`, `prop_test_power`.

## Source correspondence

`arXiv:2405.15107v1` (`alg_stability_comp.tex`):
- Section 3 (`\label{prop:test-power}`, lines 403–408) and Appendix F (lines 861–883):
  `hasLaw_binomCount`, `binomBlackBoxTest_isAssumpFreeValid`, `prop_test_power`.

## Formalization Notes

Stated with the repaired fold count `splitCount` from `BinomialCalibration` (ensuring budget
feasibility and in-bounds test features) and explicit guard $1 \le K$ on $1 / K$; see
`README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace Papers.arxiv_2405_15107
/-! ### 4. Binomial Distribution of `binomCount`, Validity, and Power -/

section BinomPower

private theorem pi_map_comp_injective {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace α] (Q : Measure α) [IsProbabilityMeasure Q]
    {f : ι → κ} (hf : Function.Injective f) :
    (Measure.pi (fun _ : κ ↦ Q)).map (fun (x : κ → α) (i : ι) ↦ x (f i)) =
      Measure.pi (fun _ : ι ↦ Q) := by
  classical
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun (x : κ → α) (i : ι) ↦ x (f i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (f i)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : κ → Set α := fun j ↦ if hj : j ∈ Set.range f then s hj.choose else Set.univ
  have ht_meas : ∀ j, MeasurableSet (t j) := fun j ↦ by
    dsimp [t]; split_ifs with hj
    · exact hs hj.choose
    · exact MeasurableSet.univ
  have hpre : (fun (x : κ → α) (i : ι) ↦ x (f i)) ⁻¹' (Set.univ.pi s) = Set.univ.pi t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, t]
    refine ⟨fun hx j ↦ ?_, fun hx i ↦ ?_⟩
    · split_ifs with hj
      · have hmem : x (f hj.choose) ∈ s hj.choose := hx hj.choose
        rwa [hj.choose_spec] at hmem
      · exact Set.mem_univ _
    · have hxi := hx (f i)
      rw [dite_eq_left ⟨i, rfl⟩] at hxi
      rwa [hf (⟨i, rfl⟩ : f i ∈ Set.range f).choose_spec] at hxi
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ j : κ, Q (t j) = ∏ j ∈ Finset.univ.image f, Q (t j) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_).symm
    have hnot : ¬ (j ∈ Set.range f) := by
      rintro ⟨i, rfl⟩; exact hj_not (Finset.mem_image_of_mem f (Finset.mem_univ i))
    dsimp only [t]; rw [dite_eq_right hnot, measure_univ]
  rw [hprod, Finset.prod_image hf.injOn]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [t]; rw [dite_eq_left ⟨i, rfl⟩, hf (⟨i, rfl⟩ : f i ∈ Set.range f).choose_spec]

private theorem infinitePi_map_fin {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] (K : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ Q)).map (fun (ξ : ℕ → α) (k : Fin K) ↦ ξ k.1) =
      Measure.pi (fun _ : Fin K ↦ Q) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun (ξ : ℕ → α) (k : Fin K) ↦ ξ k.1) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply k.1
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set α := fun i ↦ if hi : i < K then s ⟨i, hi⟩ else Set.univ
  have hpre : (fun (ξ : ℕ → α) (k : Fin K) ↦ ξ k.1) ⁻¹' (Set.univ.pi s) =
      Set.pi (Finset.univ.image (Fin.val : Fin K → ℕ)) t := by
    ext ξ
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      Finset.mem_coe, Finset.mem_image, t]
    refine ⟨?_, fun hx k ↦ ?_⟩
    · rintro hx _ ⟨k, _, rfl⟩; rw [dite_eq_left k.2]; exact hx k
    · have hk := hx k.1 ⟨k, Finset.mem_univ k, rfl⟩; rwa [dite_eq_left k.2] at hk
  rw [hpre, Measure.infinitePi_pi]
  · rw [Finset.prod_image Fin.val_injective.injOn]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [t, k.2]
  · intro i _; dsimp only [t]; split_ifs with hi
    · exact hs ⟨i, hi⟩
    · exact MeasurableSet.univ

private theorem pi_map_curry {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (Q : Measure α) [IsProbabilityMeasure Q] :
    (Measure.pi (fun _ : ι × κ ↦ Q)).map (Function.curry : (ι × κ → α) → ι → κ → α) =
      Measure.pi (fun _ : ι ↦ Measure.pi (fun _ : κ ↦ Q)) := by
  rw [← Measure.infinitePi_eq_pi, ← MeasurableEquiv.coe_curry ι κ α,
    Measure.infinitePi_map_curry (fun (_ : ι) (_ : κ) ↦ Q)]
  simp only [Measure.infinitePi_eq_pi]

private theorem pi_map_split_fin {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] {m M : ℕ} (hm : m ≤ M) :
    (Measure.pi (fun _ : Fin M ↦ Q)).map (fun x : Fin M → α ↦
      ((fun i : Fin m ↦ x ⟨i.1, lt_of_lt_of_le i.2 hm⟩),
       (fun r : Fin (M - m) ↦ x ⟨m + r.1, by omega⟩))) =
      (Measure.pi (fun _ : Fin m ↦ Q)).prod (Measure.pi (fun _ : Fin (M - m) ↦ Q)) := by
  let e : Fin m ⊕ Fin (M - m) ≃ Fin M := finSumFinEquiv.trans (finCongr (by omega))
  have h1 := (measurePreserving_piCongrLeft (fun _ : Fin M ↦ Q) e).symm.map_eq
  have h2 := (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (M - m) ↦ Q)).map_eq
  have hcomp : (⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin (M - m) ↦ α)) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin M ↦ α) e).symm) =
      fun x : Fin M → α ↦
        ((fun i : Fin m ↦ x ⟨i.1, lt_of_lt_of_le i.2 hm⟩),
         (fun r : Fin (M - m) ↦ x ⟨m + r.1, by omega⟩)) := by
    ext x <;> rfl
  rw [← hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _),
    h1, h2]

private theorem pi_prod_map_append_fin {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] (m r : ℕ) :
    ((Measure.pi (fun _ : Fin m ↦ Q)).prod (Measure.pi (fun _ : Fin r ↦ Q))).map
      (fun p : (Fin m → α) × (Fin r → α) ↦ fun idx : Fin (m + r) ↦
        if h : idx.1 < m then p.1 ⟨idx.1, h⟩ else p.2 ⟨idx.1 - m, by omega⟩) =
      Measure.pi (fun _ : Fin (m + r) ↦ Q) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun p : (Fin m → α) × (Fin r → α) ↦ fun idx : Fin (m + r) ↦
      if h : idx.1 < m then p.1 ⟨idx.1, h⟩ else p.2 ⟨idx.1 - m, by omega⟩) := by
    refine Measurable.of_eval fun idx ↦ ?_
    split_ifs with h
    · exact (measurable_pi_apply (⟨idx.1, h⟩ : Fin m)).comp measurable_fst
    · exact (measurable_pi_apply (⟨idx.1 - m, by omega⟩ : Fin r)).comp measurable_snd
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let s₁ : Fin m → Set α := fun i ↦ s ⟨i.1, by omega⟩
  let s₂ : Fin r → Set α := fun j ↦ s ⟨m + j.1, by omega⟩
  have hpre : (fun p : (Fin m → α) × (Fin r → α) ↦ fun idx : Fin (m + r) ↦
      if h : idx.1 < m then p.1 ⟨idx.1, h⟩ else p.2 ⟨idx.1 - m, by omega⟩) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi s₁) ×ˢ (Set.univ.pi s₂) := by
    ext ⟨p₁, p₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, s₁, s₂]
    refine ⟨fun hx ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun ⟨h₁, h₂⟩ idx ↦ ?_⟩
    · have hi := hx ⟨i.1, by omega⟩
      rwa [dite_eq_left i.2] at hi
    · have hj := hx ⟨m + j.1, by omega⟩
      rw [dite_eq_right (by omega : ¬ (m + j.1 < m))] at hj
      have hsub : m + j.1 - m = j.1 := by omega
      simpa only [hsub] using hj
    · split_ifs with h
      · exact h₁ ⟨idx.1, h⟩
      · have hidx : (⟨m + (idx.1 - m), by omega⟩ : Fin (m + r)) = idx := by ext; simp; omega
        simpa only [hidx] using h₂ ⟨idx.1 - m, by omega⟩
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]
  rfl

private theorem testMeasure_map_blockSample {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (N_ℓ N_u : ℕ) :
    (testMeasure P N_ℓ N_u).map
        (fun ω (k : Fin (splitCount n B_train N_ℓ N_u)) ↦ blockSample n hn B_train hB k ω) =
      Measure.pi (fun _ : Fin (splitCount n B_train N_ℓ N_u) ↦
        (Measure.pi (fun _ : Fin n ↦ P)).prod ((P.map Prod.fst).prod unitUniform)) := by
  let K := splitCount n B_train N_ℓ N_u
  have hK_train : K * n ≤ N_ℓ := splitCount_mul_le_labeled hn hB N_ℓ N_u
  have hK_tot : K * (n + 1) ≤ N_ℓ + N_u := splitCount_mul_add_one_le_total hn hB N_ℓ N_u
  have hK_add : K * n + K ≤ N_ℓ + N_u := by simpa [Nat.mul_add] using hK_tot
  let μ₁ := Measure.pi (fun _ : Fin N_ℓ ↦ P)
  let μ₂ := Measure.pi (fun _ : Fin N_u ↦ P.map Prod.fst)
  let μ₄ := Measure.infinitePi (fun _ : ℕ ↦ unitUniform)
  let f_split : (Fin N_ℓ → X × Y) → (Fin (K * n) → X × Y) × (Fin (N_ℓ - K * n) → X × Y) :=
    fun d ↦ (fun m ↦ d ⟨m.1, lt_of_lt_of_le m.2 hK_train⟩, fun r ↦ d ⟨K * n + r.1, by omega⟩)
  have hf_split_meas : Measurable f_split :=
    (Measurable.of_eval fun m ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun r ↦ measurable_pi_apply _)
  have h_split : μ₁.map f_split =
      (Measure.pi (fun _ : Fin (K * n) ↦ P)).prod (Measure.pi (fun _ : Fin (N_ℓ - K * n) ↦ P)) :=
    pi_map_split_fin P hK_train
  let f_blocks : (Fin (K * n) → X × Y) → (Fin K → Fin n → X × Y) :=
    fun v k j ↦ v ⟨k.1 * n + j.1, by have := k.2; have := j.2; nlinarith⟩
  have hf_blocks_meas : Measurable f_blocks :=
    Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦ measurable_pi_apply _
  have h_blocks : (Measure.pi (fun _ : Fin (K * n) ↦ P)).map f_blocks =
      Measure.pi (fun _ : Fin K ↦ Measure.pi (fun _ : Fin n ↦ P)) := by
    let idx_fn : Fin K × Fin n → Fin (K * n) :=
      fun p ↦ ⟨p.1.1 * n + p.2.1, by have := p.1.2; have := p.2.2; nlinarith⟩
    have hidx_inj : Function.Injective idx_fn := by
      rintro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
      have hv : k₁.1 * n + j₁.1 = k₂.1 * n + j₂.1 := congrArg Fin.val h
      have hk : k₁.1 = k₂.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (k₁.1 + 1) * n ≤ k₂.1 * n := Nat.mul_le_mul_right n hlt
          have := j₁.2; nlinarith
        · have : (k₂.1 + 1) * n ≤ k₁.1 * n := Nat.mul_le_mul_right n hgt
          have := j₂.2; nlinarith
      exact Prod.ext (Fin.ext hk) (Fin.ext (by nlinarith))
    have h_inj := pi_map_comp_injective P (f := idx_fn) hidx_inj
    have h_cur := pi_map_curry (ι := Fin K) (κ := Fin n) P
    have hcomp : (⇑(MeasurableEquiv.curry (Fin K) (Fin n) (X × Y)) ∘
        fun (v : Fin (K * n) → X × Y) (p : Fin K × Fin n) ↦ v (idx_fn p)) = f_blocks := rfl
    have hidx_meas : Measurable (fun (v : Fin (K * n) → X × Y) (p : Fin K × Fin n) ↦
        v (idx_fn p)) :=
      Measurable.of_eval fun p ↦ measurable_pi_apply (idx_fn p)
    rw [← hcomp, ← Measure.map_map (MeasurableEquiv.curry (Fin K) (Fin n) (X × Y)).measurable
      hidx_meas, h_inj]
    simpa only [MeasurableEquiv.coe_curry] using h_cur
  let f_pool : (Fin (N_ℓ - K * n) → X × Y) × (Fin N_u → X) → (Fin K → X) :=
    fun q k ↦ if h : k.1 < N_ℓ - K * n then (q.1 ⟨k.1, h⟩).1
              else q.2 ⟨k.1 - (N_ℓ - K * n), by have := k.2; omega⟩
  have hf_pool_meas : Measurable f_pool := by
    refine Measurable.of_eval fun k ↦ ?_
    dsimp only [f_pool]; split_ifs with h
    · exact measurable_fst.comp
        ((measurable_pi_apply (⟨k.1, h⟩ : Fin (N_ℓ - K * n))).comp measurable_fst)
    · exact (measurable_pi_apply
        (⟨k.1 - (N_ℓ - K * n), by have := k.2; omega⟩ : Fin N_u)).comp measurable_snd
  have h_pool : ((Measure.pi (fun _ : Fin (N_ℓ - K * n) ↦ P)).prod μ₂).map f_pool =
      Measure.pi (fun _ : Fin K ↦ P.map Prod.fst) := by
    let map_fst_vec : (Fin (N_ℓ - K * n) → X × Y) → (Fin (N_ℓ - K * n) → X) := fun d₂ r ↦ (d₂ r).1
    have hmap_fst_meas : Measurable map_fst_vec :=
      Measurable.of_eval fun r ↦ measurable_fst.comp (measurable_pi_apply r)
    have hfst_map : (Measure.pi (fun _ : Fin (N_ℓ - K * n) ↦ P)).map map_fst_vec =
        Measure.pi (fun _ : Fin (N_ℓ - K * n) ↦ P.map Prod.fst) :=
      Measure.pi_map_pi fun _ ↦ measurable_fst.aemeasurable
    have h_prod1 : ((Measure.pi (fun _ : Fin (N_ℓ - K * n) ↦ P)).prod μ₂).map
        (Prod.map map_fst_vec id) =
        (Measure.pi (fun _ : Fin (N_ℓ - K * n) ↦ P.map Prod.fst)).prod μ₂ := by
      rw [← Measure.map_prod_map _ _ hmap_fst_meas measurable_id, hfst_map, Measure.map_id]
    let app_vec : (Fin (N_ℓ - K * n) → X) × (Fin N_u → X) →
        (Fin ((N_ℓ - K * n) + N_u) → X) :=
      fun p idx ↦ if h : idx.1 < N_ℓ - K * n then p.1 ⟨idx.1, h⟩
                  else p.2 ⟨idx.1 - (N_ℓ - K * n), by omega⟩
    have happ_meas : Measurable app_vec := by
      refine Measurable.of_eval fun idx ↦ ?_
      dsimp only [app_vec]; split_ifs with h
      · exact (measurable_pi_apply (⟨idx.1, h⟩ : Fin (N_ℓ - K * n))).comp measurable_fst
      · exact (measurable_pi_apply (⟨idx.1 - (N_ℓ - K * n), by omega⟩ : Fin N_u)).comp
          measurable_snd
    have h_app := pi_prod_map_append_fin (P.map Prod.fst) (N_ℓ - K * n) N_u
    let take_fn : Fin K → Fin ((N_ℓ - K * n) + N_u) := fun k ↦ ⟨k.1, by have := k.2; omega⟩
    have htake_inj : Function.Injective take_fn := by
      intro k₁ k₂ h; dsimp only [take_fn] at h; exact Fin.ext (Fin.mk.inj h)
    let take_vec : (Fin ((N_ℓ - K * n) + N_u) → X) → (Fin K → X) := fun w k ↦ w (take_fn k)
    have htake_meas : Measurable take_vec :=
      Measurable.of_eval fun k ↦ measurable_pi_apply (take_fn k)
    have h_take := pi_map_comp_injective (P.map Prod.fst) (f := take_fn) htake_inj
    have hcomp : (take_vec ∘ app_vec ∘ Prod.map map_fst_vec id) = f_pool := by
      funext ⟨d₂, u⟩ k
      simp only [Function.comp_apply, Prod.map_apply, id_eq, take_vec, take_fn, app_vec,
        map_fst_vec, f_pool]
    rw [← hcomp,
      ← Measure.map_map htake_meas (happ_meas.comp (hmap_fst_meas.prodMap measurable_id)),
      ← Measure.map_map happ_meas (hmap_fst_meas.prodMap measurable_id), h_prod1, h_app, h_take]
  let f_data : (Fin N_ℓ → X × Y) × (Fin N_u → X) → (Fin K → Fin n → X × Y) × (Fin K → X) :=
    fun q ↦ (fun k j ↦ q.1 ⟨k.1 * n + j.1, by have := k.2; have := j.2; nlinarith⟩,
             fun k ↦ if h : K * n + k.1 < N_ℓ then (q.1 ⟨K * n + k.1, h⟩).1
                     else q.2 ⟨K * n + k.1 - N_ℓ, by have := k.2; omega⟩)
  have hf_data_meas : Measurable f_data := by
    refine (Measurable.of_eval fun k ↦ Measurable.of_eval fun j ↦
      (measurable_pi_apply _).comp measurable_fst).prodMk (Measurable.of_eval fun k ↦ ?_)
    split_ifs with h
    · exact measurable_fst.comp ((measurable_pi_apply (⟨K * n + k.1, h⟩ : Fin N_ℓ)).comp
        measurable_fst)
    · exact (measurable_pi_apply
        (⟨K * n + k.1 - N_ℓ, by have := k.2; omega⟩ : Fin N_u)).comp measurable_snd
  have h_data : (μ₁.prod μ₂).map f_data =
      (Measure.pi (fun _ : Fin K ↦ Measure.pi (fun _ : Fin n ↦ P))).prod
        (Measure.pi (fun _ : Fin K ↦ P.map Prod.fst)) := by
    have hcomp : (Prod.map f_blocks f_pool ∘ ⇑MeasurableEquiv.prodAssoc ∘ Prod.map f_split id) =
        f_data := by
      funext ⟨d, u⟩
      refine Prod.ext rfl (funext fun k ↦ ?_)
      change (if h : k.1 < N_ℓ - K * n then (d ⟨K * n + k.1, by omega⟩).1
              else u ⟨k.1 - (N_ℓ - K * n), by have := k.2; omega⟩) =
             if h : K * n + k.1 < N_ℓ then (d ⟨K * n + k.1, h⟩).1
             else u ⟨K * n + k.1 - N_ℓ, by have := k.2; omega⟩
      by_cases hk : k.1 < N_ℓ - K * n
      · rw [dite_eq_left hk, dite_eq_left (by omega : K * n + k.1 < N_ℓ)]
      · rw [dite_eq_right hk, dite_eq_right (by omega : ¬ (K * n + k.1 < N_ℓ))]
        have hsub : k.1 - (N_ℓ - K * n) = K * n + k.1 - N_ℓ := by omega
        simp only [hsub]
    rw [← hcomp, ← Measure.map_map (hf_blocks_meas.prodMap hf_pool_meas)
      (MeasurableEquiv.prodAssoc.measurable.comp (hf_split_meas.prodMap measurable_id)),
      ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (hf_split_meas.prodMap measurable_id),
      ← Measure.map_prod_map _ _ hf_split_meas measurable_id, h_split, Measure.map_id,
      Measure.prodAssoc_prod, ← Measure.map_prod_map _ _ hf_blocks_meas hf_pool_meas,
      h_blocks, h_pool]
  let f_seed : Set.Icc (0 : ℝ) 1 × (ℕ → Set.Icc (0 : ℝ) 1) → (Fin K → Set.Icc (0 : ℝ) 1) :=
    fun p (k : Fin K) ↦ p.2 k.1
  have hf_seed_meas : Measurable f_seed :=
    (Measurable.of_eval fun (k : Fin K) ↦ measurable_pi_apply k.1).comp measurable_snd
  have h_seed : (unitUniform.prod μ₄).map f_seed = Measure.pi (fun _ : Fin K ↦ unitUniform) := by
    have hcomp : ((fun (ξ : ℕ → Set.Icc (0 : ℝ) 1) (k : Fin K) ↦ ξ k.1) ∘ Prod.snd) = f_seed := rfl
    rw [← hcomp, ← Measure.map_map (Measurable.of_eval fun k ↦ measurable_pi_apply k.1)
      measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, infinitePi_map_fin]
  have h_reassoc : (testMeasure P N_ℓ N_u).map MeasurableEquiv.prodAssoc.symm =
      (μ₁.prod μ₂).prod (unitUniform.prod μ₄) := by
    change (μ₁.prod (μ₂.prod (unitUniform.prod μ₄))).map MeasurableEquiv.prodAssoc.symm =
      (μ₁.prod μ₂).prod (unitUniform.prod μ₄)
    rw [← Measure.prodAssoc_prod, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
      MeasurableEquiv.prodAssoc.measurable]
    simp
  have h_all : (testMeasure P N_ℓ N_u).map
      (⇑MeasurableEquiv.prodAssoc ∘ Prod.map f_data f_seed ∘
        ⇑MeasurableEquiv.prodAssoc.symm) =
      (Measure.pi (fun _ : Fin K ↦ Measure.pi (fun _ : Fin n ↦ P))).prod
        ((Measure.pi (fun _ : Fin K ↦ P.map Prod.fst)).prod
          (Measure.pi (fun _ : Fin K ↦ unitUniform))) := by
    rw [← Measure.map_map MeasurableEquiv.prodAssoc.measurable
      ((hf_data_meas.prodMap hf_seed_meas).comp MeasurableEquiv.prodAssoc.symm.measurable),
      ← Measure.map_map (hf_data_meas.prodMap hf_seed_meas)
        MeasurableEquiv.prodAssoc.symm.measurable, h_reassoc,
      ← Measure.map_prod_map _ _ hf_data_meas hf_seed_meas, h_data, h_seed,
      Measure.prodAssoc_prod]
  let e_inner := (MeasurableEquiv.arrowProdEquivProdArrow X (Set.Icc (0 : ℝ) 1) (Fin K)).symm
  let e_outer := (MeasurableEquiv.arrowProdEquivProdArrow (Fin n → X × Y)
    (X × Set.Icc (0 : ℝ) 1) (Fin K)).symm
  have he_inner : ((Measure.pi (fun _ : Fin K ↦ P.map Prod.fst)).prod
      (Measure.pi (fun _ : Fin K ↦ unitUniform))).map e_inner =
      Measure.pi (fun _ : Fin K ↦ (P.map Prod.fst).prod unitUniform) :=
    (measurePreserving_arrowProdEquivProdArrow X (Set.Icc (0 : ℝ) 1) (Fin K)
      (fun _ ↦ P.map Prod.fst) (fun _ ↦ unitUniform)).symm.map_eq
  have he_outer : ((Measure.pi (fun _ : Fin K ↦ Measure.pi (fun _ : Fin n ↦ P))).prod
      (Measure.pi (fun _ : Fin K ↦ (P.map Prod.fst).prod unitUniform))).map e_outer =
      Measure.pi (fun _ : Fin K ↦
        (Measure.pi (fun _ : Fin n ↦ P)).prod ((P.map Prod.fst).prod unitUniform)) :=
    (measurePreserving_arrowProdEquivProdArrow (Fin n → X × Y) (X × Set.Icc (0 : ℝ) 1) (Fin K)
      (fun _ ↦ Measure.pi (fun _ : Fin n ↦ P))
      (fun _ ↦ (P.map Prod.fst).prod unitUniform)).symm.map_eq
  let id_train : (Fin K → Fin n → X × Y) → (Fin K → Fin n → X × Y) := id
  have hid_train_meas : Measurable id_train := measurable_id
  have hcomp_final : ((⇑e_outer ∘ Prod.map id_train ⇑e_inner) ∘
      (⇑MeasurableEquiv.prodAssoc ∘ Prod.map f_data f_seed ∘
        ⇑MeasurableEquiv.prodAssoc.symm)) =
      fun ω (k : Fin K) ↦ blockSample n hn B_train hB k ω := by
    funext ω k; rfl
  rw [← hcomp_final,
    ← Measure.map_map (e_outer.measurable.comp (hid_train_meas.prodMap e_inner.measurable))
      (MeasurableEquiv.prodAssoc.measurable.comp
        ((hf_data_meas.prodMap hf_seed_meas).comp MeasurableEquiv.prodAssoc.symm.measurable)),
    h_all, ← Measure.map_map e_outer.measurable (hid_train_meas.prodMap e_inner.measurable),
    ← Measure.map_prod_map _ _ hid_train_meas e_inner.measurable,
    show id_train = id from rfl, Measure.map_id, he_inner, he_outer]

private theorem stabMeasure_map_toBlock {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] (n : ℕ) :
    (stabMeasure P n).map (fun z : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 ↦
      (trainPrefixN n z.1, (z.1 (Fin.last n)).1, z.2)) =
      (Measure.pi (fun _ : Fin n ↦ P)).prod ((P.map Prod.fst).prod unitUniform) := by
  let e_last := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X × Y) (Fin.last n)
  have he_last : (Measure.pi (fun _ : Fin (n + 1) ↦ P)).map e_last =
      P.prod (Measure.pi (fun _ : Fin n ↦ P)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) (Fin.last n)).map_eq
  have hcomp : (⇑MeasurableEquiv.prodAssoc ∘ Prod.map Prod.swap id ∘
      Prod.map (Prod.map Prod.fst id) id ∘ Prod.map e_last id) =
      fun z : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 ↦
        (trainPrefixN n z.1, (z.1 (Fin.last n)).1, z.2) := by
    funext ⟨d, ξ⟩
    have h1_eq : (e_last d).1 = d (Fin.last n) := by simp [e_last]
    have h2_eq : ∀ j : Fin n, (e_last d).2 j = d j.castSucc := by
      intro j
      have hj := congrFun (e_last.symm_apply_apply d) ((Fin.last n).succAbove j)
      simpa [e_last] using hj
    change ((e_last d).2, ((e_last d).1.1, ξ)) = (fun j ↦ d j.castSucc, ((d (Fin.last n)).1, ξ))
    have hfst : (e_last d).2 = fun j ↦ d j.castSucc := funext h2_eq
    have hsnd : ((e_last d).1.1, ξ) = ((d (Fin.last n)).1, ξ) := by rw [h1_eq]
    exact Prod.ext hfst hsnd
  rw [← hcomp, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable (by fun_prop),
    ← Measure.map_map (measurable_swap.prodMap measurable_id) (by fun_prop),
    ← Measure.map_map ((measurable_fst.prodMap measurable_id).prodMap measurable_id)
      (e_last.measurable.prodMap measurable_id),
    stabMeasure_def, ← Measure.map_prod_map _ _ e_last.measurable measurable_id,
    he_last, Measure.map_id,
    ← Measure.map_prod_map _ _ (measurable_fst.prodMap measurable_id) measurable_id,
    ← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id, Measure.map_id,
    ← Measure.map_prod_map _ _ measurable_swap measurable_id, Measure.prod_swap, Measure.map_id,
    Measure.prodAssoc_prod]

private theorem hasLaw_blockExceed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) :
    HasLaw (blockExceed A hn ε)
      (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0
        ⟨instabilityProb A P hn ε, instabilityProb_nonneg A P hn ε,
          instabilityProb_le_one A P hn ε⟩)
      ((Measure.pi (fun _ : Fin n ↦ P)).prod ((P.map Prod.fst).prod unitUniform)) := by
  let μ₀ := (Measure.pi (fun _ : Fin n ↦ P)).prod ((P.map Prod.fst).prod unitUniform)
  let pδ : unitInterval := ⟨instabilityProb A P hn ε, instabilityProb_nonneg A P hn ε,
    instabilityProb_le_one A P hn ε⟩
  refine ⟨(measurable_blockExceed A hn ε).aemeasurable, ?_⟩
  have htoBlock_meas : Measurable (fun z : (Fin (n + 1) → X × Y) × Set.Icc (0 : ℝ) 1 ↦
      (trainPrefixN n z.1, (z.1 (Fin.last n)).1, z.2)) :=
    (Measurable.of_eval fun j ↦ (measurable_pi_apply j.castSucc).comp measurable_fst).prodMk
      ((measurable_fst.comp ((measurable_pi_apply (Fin.last n)).comp measurable_fst)).prodMk
        measurable_snd)
  have hprob_gt : μ₀.real {b | ε < blockPredDiff A hn b} = instabilityProb A P hn ε := by
    change ((Measure.pi (fun _ : Fin n ↦ P)).prod ((P.map Prod.fst).prod unitUniform)).real
      {b | ε < blockPredDiff A hn b} = instabilityProb A P hn ε
    rw [← stabMeasure_map_toBlock P n,
      map_measureReal_apply htoBlock_meas
        (measurableSet_lt measurable_const (measurable_blockPredDiff A hn)),
      instabilityProb_def]
    congr 1
  have hs_meas : MeasurableSet {b | ε < blockPredDiff A hn b} :=
    measurableSet_lt measurable_const (measurable_blockPredDiff A hn)
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [map_measureReal_apply (measurable_blockExceed A hn ε) (measurableSet_singleton k)]
  match k with
  | 0 =>
    have hpre : blockExceed A hn ε ⁻¹' {0} = {b | ε < blockPredDiff A hn b}ᶜ := by
      ext b; simp [blockExceed_def]
    rw [hpre, probReal_compl_eq_one_sub hs_meas, hprob_gt]; simp
  | 1 =>
    have hpre : blockExceed A hn ε ⁻¹' {1} = {b | ε < blockPredDiff A hn b} := by
      ext b; simp [blockExceed_def]
    rw [hpre, hprob_gt]; simp
  | k + 2 =>
    have hpre : blockExceed A hn ε ⁻¹' {k + 2} = ∅ := by
      ext b
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, blockExceed_def]
      split_ifs <;> simp
    rw [hpre, measureReal_empty]; simp

/-- Under `testMeasure P N_ℓ N_u`, the exceedance count `binomCount` follows the binomial
distribution $\mathrm{Bin}(\lfloor \kappa_{\mathrm{eff}} \rfloor_+, \delta^*_\epsilon)$. -/
theorem hasLaw_binomCount {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : Algorithm X Y) (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {B_train : ℝ} (hB : 0 ≤ B_train) (ε : ℝ) (N_ℓ N_u : ℕ) :
    HasLaw (binomCount A n hn B_train hB ε (N_ℓ := N_ℓ) (N_u := N_u))
      (ProbabilityTheory.binomial (splitCount n B_train N_ℓ N_u)
        ⟨instabilityProb A P hn ε, instabilityProb_nonneg A P hn ε,
          instabilityProb_le_one A P hn ε⟩)
      (testMeasure P N_ℓ N_u) := by
  let K := splitCount n B_train N_ℓ N_u
  let μ₀ := (Measure.pi (fun _ : Fin n ↦ P)).prod ((P.map Prod.fst).prod unitUniform)
  let pδ : unitInterval := ⟨instabilityProb A P hn ε, instabilityProb_nonneg A P hn ε,
    instabilityProb_le_one A P hn ε⟩
  have hmap := testMeasure_map_blockSample P n hn B_train hB N_ℓ N_u
  have hblock_law (k : Fin K) :
      HasLaw (blockSample n hn B_train hB k) μ₀ (testMeasure P N_ℓ N_u) := by
    refine ⟨(measurable_blockSample n hn B_train hB k).aemeasurable, ?_⟩
    have hev : (blockSample n hn B_train hB k (X := X) (Y := Y)) =
        (Function.eval k) ∘ (fun ω (j : Fin K) ↦ blockSample n hn B_train hB j ω) := rfl
    rw [hev, ← Measure.map_map (measurable_pi_apply k)
      (Measurable.of_eval fun j ↦ measurable_blockSample n hn B_train hB j), hmap,
      (measurePreserving_eval (fun _ : Fin K ↦ μ₀) k).map_eq]
  have hindep_blocks :
      iIndepFun (fun (k : Fin K) ω ↦ blockSample n hn B_train hB k ω) (testMeasure P N_ℓ N_u) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun k ↦
      (measurable_blockSample n hn B_train hB k).aemeasurable, hmap]
    congr 1; funext k; exact (hblock_law k).map_eq.symm
  have hindep_ind :
      iIndepFun (fun (k : Fin K) ω ↦ blockExceed A hn ε (blockSample n hn B_train hB k ω))
        (testMeasure P N_ℓ N_u) :=
    hindep_blocks.comp (fun _ ↦ blockExceed A hn ε) (fun _ ↦ measurable_blockExceed A hn ε)
  have hlaw_ind (k : Fin K) :
      HasLaw (fun ω ↦ blockExceed A hn ε (blockSample n hn B_train hB k ω))
        (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 pδ) (testMeasure P N_ℓ N_u) :=
    (hasLaw_blockExceed A P hn ε).comp (hblock_law k)
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep_ind hlaw_ind
  rw [Fintype.card_fin] at hsum
  exact hsum

private theorem testMeasure_indep_binomCount_seed {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (A : Algorithm X Y) (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {n : ℕ} (hn : 1 ≤ n) {B_train : ℝ} (hB : 0 ≤ B_train) (ε : ℝ) (N_ℓ N_u : ℕ) :
    IndepFun (binomCount A n hn B_train hB ε (N_ℓ := N_ℓ) (N_u := N_u))
      (fun ω : TestSample X Y N_ℓ N_u ↦ ω.2.2.1) (testMeasure P N_ℓ N_u) ∧
    (testMeasure P N_ℓ N_u).map (fun ω : TestSample X Y N_ℓ N_u ↦ ω.2.2.1) = unitUniform := by
  let μ₁ := Measure.pi (fun _ : Fin N_ℓ ↦ P)
  let μ₂ := Measure.pi (fun _ : Fin N_u ↦ P.map Prod.fst)
  let μ₄ := Measure.infinitePi (fun _ : ℕ ↦ unitUniform)
  let μ_base := μ₁.prod (μ₂.prod μ₄)
  let unrearr : ((Fin N_ℓ → X × Y) × (Fin N_u → X) × (ℕ → Set.Icc (0 : ℝ) 1)) ×
      Set.Icc (0 : ℝ) 1 → TestSample X Y N_ℓ N_u :=
    fun q ↦ (q.1.1, q.1.2.1, q.2, q.1.2.2)
  have hunrearr_meas : Measurable unrearr := by dsimp only [unrearr]; fun_prop
  have hmap_base : (μ_base.prod unitUniform).map unrearr = testMeasure P N_ℓ N_u := by
    have hcomp : (Prod.map id (Prod.map id Prod.swap) ∘
        Prod.map id ⇑MeasurableEquiv.prodAssoc ∘ ⇑MeasurableEquiv.prodAssoc) = unrearr := by
      funext ⟨⟨d, u, ξ⟩, ζ⟩; rfl
    rw [← hcomp, ← Measure.map_map (measurable_id.prodMap (measurable_id.prodMap measurable_swap))
      (by fun_prop), ← Measure.map_map (measurable_id.prodMap MeasurableEquiv.prodAssoc.measurable)
      MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod,
      ← Measure.map_prod_map _ _ measurable_id MeasurableEquiv.prodAssoc.measurable,
      Measure.map_id, Measure.prodAssoc_prod, testMeasure_def,
      ← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap measurable_swap),
      ← Measure.map_prod_map _ _ measurable_id measurable_swap,
      Measure.map_id, Measure.map_id, Measure.prod_swap]
  let countBase : (Fin N_ℓ → X × Y) × (Fin N_u → X) × (ℕ → Set.Icc (0 : ℝ) 1) → ℕ :=
    fun b ↦ binomCount A n hn B_train hB ε (b.1, b.2.1, ⟨0, le_rfl, zero_le_one⟩, b.2.2)
  have hcount_comp : binomCount A n hn B_train hB ε ∘ unrearr = fun q ↦ countBase q.1 := by
    funext ⟨⟨d, u, ξ⟩, ζ⟩
    simp only [Function.comp_apply, unrearr, countBase, binomCount_eq_sum_blockExceed,
      blockSample_def, pooledFeature_def]
  have hcountBase_meas : Measurable countBase :=
    (measurable_binomCount A n hn B_train hB ε N_ℓ N_u).comp (by fun_prop)
  have hind_base : IndepFun (fun q ↦ countBase q.1) (fun q ↦ q.2) (μ_base.prod unitUniform) :=
    indepFun_prod hcountBase_meas measurable_id
  let seedProj : TestSample X Y N_ℓ N_u → Set.Icc (0 : ℝ) 1 := fun ω ↦ ω.2.2.1
  have hseed_meas : Measurable seedProj :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hseed_comp : seedProj ∘ unrearr = Prod.snd := rfl
  change IndepFun (binomCount A n hn B_train hB ε) seedProj (testMeasure P N_ℓ N_u) ∧
    (testMeasure P N_ℓ N_u).map seedProj = unitUniform
  refine ⟨?_, ?_⟩
  · rw [← hmap_base, indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    rw [Measure.map_apply hunrearr_meas
        (hs.preimage (measurable_binomCount A n hn B_train hB ε N_ℓ N_u)),
      Measure.map_apply hunrearr_meas (ht.preimage hseed_meas),
      Measure.map_apply hunrearr_meas
        ((hs.preimage (measurable_binomCount A n hn B_train hB ε N_ℓ N_u)).inter
          (ht.preimage hseed_meas))]
    have hpre1 : unrearr ⁻¹' (binomCount A n hn B_train hB ε ⁻¹' s) =
        (fun q ↦ countBase q.1) ⁻¹' s := by rw [← Set.preimage_comp, hcount_comp]
    have hpre2 : unrearr ⁻¹' (seedProj ⁻¹' t) = (fun q ↦ q.2) ⁻¹' t := by
      rw [← Set.preimage_comp, hseed_comp]
    rw [Set.preimage_inter, hpre1, hpre2]
    exact hind_base.measure_inter_preimage_eq_mul s t hs ht
  · rw [← hmap_base, Measure.map_map hseed_meas hunrearr_meas, hseed_comp,
      Measure.map_snd_prod, measure_univ, one_smul]

/-- Exact formula for the rejection probability `testPower` of `binomBlackBoxTest` in terms of
the binomial law of `binomCount` and the randomized threshold `(k_*, a_*)`. -/
theorem binomBlackBoxTest_testPower_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) (P : Measure (X × Y)) [IsProbabilityMeasure P] (N_ℓ N_u : ℕ) :
    testPower (binomBlackBoxTest n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1) A P N_ℓ N_u =
      (ProbabilityTheory.binomial (splitCount n B_train N_ℓ N_u)
          ⟨instabilityProb A P hn ε, instabilityProb_nonneg A P hn ε,
            instabilityProb_le_one A P hn ε⟩).real
        {j : ℕ | j < binomCutoffK (splitCount n B_train N_ℓ N_u) δ α hδ0 hδ1 hα0 hα1} +
      binomCutoffA (splitCount n B_train N_ℓ N_u) δ α hδ0 hδ1 hα0 hα1 *
        (ProbabilityTheory.binomial (splitCount n B_train N_ℓ N_u)
            ⟨instabilityProb A P hn ε, instabilityProb_nonneg A P hn ε,
              instabilityProb_le_one A P hn ε⟩).real
          {binomCutoffK (splitCount n B_train N_ℓ N_u) δ α hδ0 hδ1 hα0 hα1} := by
  let K := splitCount n B_train N_ℓ N_u
  let k₀ := binomCutoffK K δ α hδ0 hδ1 hα0 hα1
  let a₀ := binomCutoffA K δ α hδ0 hδ1 hα0 hα1
  let pδ : unitInterval := ⟨instabilityProb A P hn ε, instabilityProb_nonneg A P hn ε,
    instabilityProb_le_one A P hn ε⟩
  let μ := testMeasure P N_ℓ N_u
  have hlaw := hasLaw_binomCount A P hn hB ε N_ℓ N_u
  obtain ⟨hind, hseed_map⟩ := testMeasure_indep_binomCount_seed A P hn hB ε N_ℓ N_u
  have hB_meas : Measurable (binomCount A n hn B_train hB ε (N_ℓ := N_ℓ) (N_u := N_u)) :=
    measurable_binomCount A n hn B_train hB ε N_ℓ N_u
  have hζ_meas : Measurable (fun ω : TestSample X Y N_ℓ N_u ↦ ω.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hE2_meas : MeasurableSet
      ({ω : TestSample X Y N_ℓ N_u | binomCount A n hn B_train hB ε ω = k₀} ∩
       {ω : TestSample X Y N_ℓ N_u | (ω.2.2.1 : ℝ) ≤ a₀}) :=
    (hB_meas (measurableSet_singleton k₀)).inter
      ((measurable_subtype_coe.comp hζ_meas) measurableSet_Iic)
  have hdisj : Disjoint
      {ω : TestSample X Y N_ℓ N_u | binomCount A n hn B_train hB ε ω < k₀}
      ({ω : TestSample X Y N_ℓ N_u | binomCount A n hn B_train hB ε ω = k₀} ∩
       {ω : TestSample X Y N_ℓ N_u | (ω.2.2.1 : ℝ) ≤ a₀}) := by
    rw [Set.disjoint_left]; intro ω h1 h2; exact (ne_of_lt h1) h2.1
  have hset : {ω : TestSample X Y N_ℓ N_u |
      (binomBlackBoxTest n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1).output A ω = true} =
      {ω | binomCount A n hn B_train hB ε ω < k₀} ∪
      ({ω | binomCount A n hn B_train hB ε ω = k₀} ∩ {ω | (ω.2.2.1 : ℝ) ≤ a₀}) := by
    ext ω; exact binomBlackBoxTest_output_eq_true n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1 A ω
  rw [testPower_def, hset, measureReal_union hdisj hE2_meas]
  have hm1 : μ.real {ω | binomCount A n hn B_train hB ε ω < k₀} =
      (ProbabilityTheory.binomial K pδ).real {j : ℕ | j < k₀} := by
    have hpre : {ω : TestSample X Y N_ℓ N_u | binomCount A n hn B_train hB ε ω < k₀} =
        binomCount A n hn B_train hB ε ⁻¹' {j : ℕ | j < k₀} := rfl
    have hIio : MeasurableSet ({j : ℕ | j < k₀} : Set ℕ) := measurableSet_Iio (a := k₀)
    rw [hpre, ← hlaw.map_eq, map_measureReal_apply hB_meas hIio]
  have hm2 : μ.real ({ω | binomCount A n hn B_train hB ε ω = k₀} ∩
      {ω | (ω.2.2.1 : ℝ) ≤ a₀}) =
      a₀ * (ProbabilityTheory.binomial K pδ).real {k₀} := by
    let sB : Set ℕ := {k₀}
    let sζ : Set (Set.Icc (0 : ℝ) 1) := {ζ : Set.Icc (0 : ℝ) 1 | (ζ : ℝ) ≤ a₀}
    have hIic : MeasurableSet sζ := measurable_subtype_coe measurableSet_Iic
    have hinter_eq : μ ((binomCount A n hn B_train hB ε ⁻¹' sB) ∩
        ((fun ω : TestSample X Y N_ℓ N_u ↦ ω.2.2.1) ⁻¹' sζ)) =
        μ (binomCount A n hn B_train hB ε ⁻¹' sB) *
        μ ((fun ω : TestSample X Y N_ℓ N_u ↦ ω.2.2.1) ⁻¹' sζ) :=
      hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton k₀) hIic
    have hreal : μ.real ({ω | binomCount A n hn B_train hB ε ω = k₀} ∩
        {ω | (ω.2.2.1 : ℝ) ≤ a₀}) =
        μ.real (binomCount A n hn B_train hB ε ⁻¹' sB) *
        μ.real ((fun ω : TestSample X Y N_ℓ N_u ↦ ω.2.2.1) ⁻¹' sζ) := by
      change (μ ((binomCount A n hn B_train hB ε ⁻¹' sB) ∩
        ((fun ω : TestSample X Y N_ℓ N_u ↦ ω.2.2.1) ⁻¹' sζ))).toReal = _
      rw [hinter_eq, ENNReal.toReal_mul]; rfl
    have hB_k : μ.real (binomCount A n hn B_train hB ε ⁻¹' sB) =
        (ProbabilityTheory.binomial K pδ).real {k₀} := by
      rw [← hlaw.map_eq, map_measureReal_apply hB_meas (measurableSet_singleton k₀)]
    have ha_spec := binomCutoff_spec K δ α hδ0 hδ1 hα0 hα1
    have hζ_a : μ.real ((fun ω : TestSample X Y N_ℓ N_u ↦ ω.2.2.1) ⁻¹' sζ) = a₀ := by
      rw [← map_measureReal_apply hζ_meas hIic,
        hseed_map, unitUniform_real_Iic_coe ha_spec.1 ha_spec.2.1.le]
    rw [hreal, hB_k, hζ_a, mul_comm]
  rw [hm1, hm2]

private theorem binomial_real_Iic_le_of_le_prob (K k : ℕ) {p q : unitInterval} (hpq : p ≤ q) :
    (ProbabilityTheory.binomial K q).real (Set.Iic k) ≤
      (ProbabilityTheory.binomial K p).real (Set.Iic k) := by
  have hcdf_q : cdf (ProbabilityTheory.binomial K q |>.map (Nat.cast : ℕ → ℝ)) (k : ℝ) =
      (ProbabilityTheory.binomial K q).real (Set.Iic k) := by
    rw [Measure.cdf_map_natCast _ (Nat.cast_nonneg k), Nat.floor_natCast]
  have hcdf_p : cdf (ProbabilityTheory.binomial K p |>.map (Nat.cast : ℕ → ℝ)) (k : ℝ) =
      (ProbabilityTheory.binomial K p).real (Set.Iic k) := by
    rw [Measure.cdf_map_natCast _ (Nat.cast_nonneg k), Nat.floor_natCast]
  rw [← hcdf_q, ← hcdf_p]
  exact TauCeti.Probability.cdf_map_cast_binomial_le_of_le_prob K hpq (k : ℝ)

private theorem binomial_real_Iio_le_of_le_prob (K k : ℕ) {p q : unitInterval} (hpq : p ≤ q) :
    (ProbabilityTheory.binomial K q).real {j : ℕ | j < k} ≤
      (ProbabilityTheory.binomial K p).real {j : ℕ | j < k} := by
  cases k with
  | zero => simp
  | succ m =>
    have hset : ({j : ℕ | j < m + 1} : Set ℕ) = Set.Iic m := by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_Iic]; omega
    rw [hset]
    exact binomial_real_Iic_le_of_le_prob K m hpq

/-- Assumption-free validity of `binomBlackBoxTest` at level $\alpha$: for every probability
measure $P$, every symmetric algorithm $\mathcal{A}$ that is not $(\epsilon, \delta)$-stable on
$(P, n)$, and all $N_\ell, N_u \ge 0$, the rejection probability is at most $\alpha$. -/
theorem binomBlackBoxTest_isAssumpFreeValid {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    IsAssumpFreeValid (X := X) (Y := Y)
      (binomBlackBoxTest n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1) n hn ε δ α := by
  rw [isAssumpFreeValid_iff]
  intro P _ A hsym huns N_ℓ N_u
  have hδ_lt : δ < instabilityProb A P hn ε := by
    rw [isAlgStable_iff] at huns; by_contra hle; exact huns ⟨hsym, le_of_not_gt hle⟩
  let K := splitCount n B_train N_ℓ N_u
  let k₀ := binomCutoffK K δ α hδ0 hδ1 hα0 hα1
  let a₀ := binomCutoffA K δ α hδ0 hδ1 hα0 hα1
  let pδ : unitInterval := ⟨δ, hδ0, hδ1.le⟩
  let p_star : unitInterval := ⟨instabilityProb A P hn ε, instabilityProb_nonneg A P hn ε,
    instabilityProb_le_one A P hn ε⟩
  have hpq : pδ ≤ p_star := hδ_lt.le
  have hspec := binomCutoff_spec K δ α hδ0 hδ1 hα0 hα1
  have hdecomp (q : unitInterval) :
      (ProbabilityTheory.binomial K q).real {j : ℕ | j < k₀} +
        a₀ * (ProbabilityTheory.binomial K q).real {k₀} =
      (1 - a₀) * (ProbabilityTheory.binomial K q).real {j : ℕ | j < k₀} +
        a₀ * (ProbabilityTheory.binomial K q).real (Set.Iic k₀) := by
    have hun : (Set.Iic k₀ : Set ℕ) = {j : ℕ | j < k₀} ∪ {k₀} := by
      ext j; simp only [Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega
    rw [hun, measureReal_union (Set.disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton k₀)]
    ring
  rw [binomBlackBoxTest_testPower_eq, hdecomp p_star]
  calc (1 - a₀) * (ProbabilityTheory.binomial K p_star).real {j : ℕ | j < k₀} +
        a₀ * (ProbabilityTheory.binomial K p_star).real (Set.Iic k₀)
      ≤ (1 - a₀) * (ProbabilityTheory.binomial K pδ).real {j : ℕ | j < k₀} +
        a₀ * (ProbabilityTheory.binomial K pδ).real (Set.Iic k₀) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (binomial_real_Iio_le_of_le_prob K k₀ hpq)
            (sub_nonneg.mpr hspec.2.1.le))
          (mul_le_mul_of_nonneg_left (binomial_real_Iic_le_of_le_prob K k₀ hpq) hspec.1)
    _ = (ProbabilityTheory.binomial K pδ).real {j : ℕ | j < k₀} +
        a₀ * (ProbabilityTheory.binomial K pδ).real {k₀} := (hdecomp pδ).symm
    _ = α := hspec.2.2

/-- Exact power formula for `binomBlackBoxTest`: when $K = \lfloor \kappa_{\mathrm{eff}}
\rfloor_+ \ge 1$ and $\delta < 1 - \alpha^{1/K}$,
$\mathbb{P}_P\{\widehat{T}_{\mathrm{Binom}}(\mathcal{A}, \mathcal{D}_\ell, \mathcal{D}_u) = 1\} =
\alpha \left(\frac{1 - \delta^*_\epsilon}{1 - \delta}\right)^K$. -/
theorem prop_test_power {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) (hn : 1 ≤ n) (B_train : ℝ) (hB : 0 ≤ B_train) (ε δ α : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (A : Algorithm X Y) (P : Measure (X × Y)) [IsProbabilityMeasure P] (N_ℓ N_u : ℕ)
    (hK : 1 ≤ splitCount n B_train N_ℓ N_u)
    (hδ_lt : δ < 1 - α ^ (1 / (splitCount n B_train N_ℓ N_u : ℝ))) :
    testPower (binomBlackBoxTest n hn B_train hB ε δ α hδ0 hδ1 hα0 hα1) A P N_ℓ N_u =
      α * ((1 - instabilityProb A P hn ε) / (1 - δ)) ^ (splitCount n B_train N_ℓ N_u) := by
  let K := splitCount n B_train N_ℓ N_u
  obtain ⟨hk0, ha0⟩ := binomCutoff_eq_zero_of_lt K δ α hδ0 hδ1 hα0 hα1 hK hδ_lt
  rw [binomBlackBoxTest_testPower_eq, hk0, ha0]
  have hzero : ({j : ℕ | j < 0} : Set ℕ) = ∅ := by ext j; simp
  rw [hzero, measureReal_empty, zero_add, ProbabilityTheory.binomial_real_zero]
  change α / (1 - δ) ^ K * (1 - instabilityProb A P hn ε) ^ K =
    α * ((1 - instabilityProb A P hn ε) / (1 - δ)) ^ K
  rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]

end BinomPower

end Papers.arxiv_2405_15107
