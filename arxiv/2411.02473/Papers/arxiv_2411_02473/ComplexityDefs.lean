module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar, "Schmidt Decomposition of
   Multipartite States", arXiv:2411.02473 (v5), https://arxiv.org/abs/2411.02473. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Nth
public import PaperLib.Computability.Complexity.Partition
public import Papers.arxiv_2411_02473.Defs

import Mathlib.NumberTheory.Chebyshev

/-!
# Complexity Definitions and Prime Bounds for `SCHMIDT-PARTITION`

Defines the canonical `SCHMIDT-PARTITION` decision problem (`SchmidtPartitionInstance`,
`SchmidtPartitionInstance.IsWellFormed`, `encodeSchmidtPartition`, `schmidtPartitionLanguage`,
`maxBipartitionSchmidtRank`), concrete yes/no separation witnesses, the quantum bipartite
Schmidt-rank equivalence bridge (`exists_bipartition_hasPartitionedSchmidtDecomp_iff`), and the
effective Chebyshev prime upper bound `nth_prime_le`, all under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2411.02473v5`): lines 525–538
  (`SCHMIDT-PARTITION` decision and optimization formulations).
-/

public section

namespace Papers.arxiv_2411_02473

open Computability

/-! ### 1. `SCHMIDT-PARTITION` instance, binary encoding, and witnesses -/

/-- Decision instance for `SCHMIDT-PARTITION`: a list of subsystem dimensions `dims` and a
target bipartite Schmidt rank threshold `target`. -/
@[ext]
structure SchmidtPartitionInstance where
  /-- Local Hilbert-space dimensions of the subsystems. -/
  dims : List ℕ
  /-- Target bipartite Schmidt rank threshold `K`. -/
  target : ℕ
  deriving DecidableEq

/-- Well-formedness of a `SchmidtPartitionInstance`: all subsystem dimensions and the target
threshold are at least `1`. -/
def SchmidtPartitionInstance.IsWellFormed (I : SchmidtPartitionInstance) : Prop :=
  (∀ d ∈ I.dims, 1 ≤ d) ∧ 1 ≤ I.target

/-- Definitional expansion of `SchmidtPartitionInstance.IsWellFormed`. -/
theorem SchmidtPartitionInstance.isWellFormed_def (I : SchmidtPartitionInstance) :
    I.IsWellFormed = ((∀ d ∈ I.dims, 1 ≤ d) ∧ 1 ≤ I.target) := by rfl

/-- Equivalence characterization of `SchmidtPartitionInstance.IsWellFormed`. -/
@[simp, grind =]
theorem SchmidtPartitionInstance.isWellFormed_iff (I : SchmidtPartitionInstance) :
    I.IsWellFormed ↔ (∀ d ∈ I.dims, 1 ≤ d) ∧ 1 ≤ I.target := by rfl

/-- Decidability instance for `SchmidtPartitionInstance.IsWellFormed`. -/
instance instDecidableSchmidtPartitionInstanceIsWellFormed (I : SchmidtPartitionInstance) :
    Decidable I.IsWellFormed :=
  inferInstanceAs (Decidable ((∀ d ∈ I.dims, 1 ≤ d) ∧ 1 ≤ I.target))

/-- Binary encoding of a `SchmidtPartitionInstance` via `encodeBinaryNatList`. -/
def encodeSchmidtPartition (I : SchmidtPartitionInstance) : List Bool :=
  encodeBinaryNatList (I.target :: I.dims)

/-- Definitional expansion of `encodeSchmidtPartition`. -/
theorem encodeSchmidtPartition_def (I : SchmidtPartitionInstance) :
    encodeSchmidtPartition I = encodeBinaryNatList (I.target :: I.dims) := by rfl

/-- Injectivity of `encodeSchmidtPartition`. -/
theorem encodeSchmidtPartition_injective : Function.Injective encodeSchmidtPartition := by
  intro I₁ I₂ h
  have hcons := encodeBinaryNatList_injective h
  cases I₁; cases I₂; simp only [List.cons.injEq] at hcons
  rcases hcons with ⟨rfl, rfl⟩; rfl

/-- Length lower bound on `encodeSchmidtPartition`. -/
theorem length_add_one_le_length_encodeSchmidtPartition (I : SchmidtPartitionInstance) :
    I.dims.length + 1 ≤ (encodeSchmidtPartition I).length := by
  simpa [encodeSchmidtPartition_def] using
    length_le_length_encodeBinaryNatList (I.target :: I.dims)

/-- The `SCHMIDT-PARTITION` decision language: well-formed instances admitting a bipartition
`(E, Eᶜ)` whose subsystem dimension products both meet `I.target`. -/
def schmidtPartitionLanguage : Set SchmidtPartitionInstance :=
  {I | I.IsWellFormed ∧ ∃ E : Finset (Fin I.dims.length),
    I.target ≤ (∏ i ∈ E, I.dims[i]) ∧ I.target ≤ (∏ i ∈ Eᶜ, I.dims[i])}

/-- Definitional expansion of `schmidtPartitionLanguage`. -/
theorem schmidtPartitionLanguage_def :
    schmidtPartitionLanguage = {I : SchmidtPartitionInstance | I.IsWellFormed ∧
      ∃ E : Finset (Fin I.dims.length),
        I.target ≤ (∏ i ∈ E, I.dims[i]) ∧ I.target ≤ (∏ i ∈ Eᶜ, I.dims[i])} := by rfl

/-- Membership characterization of `schmidtPartitionLanguage`. -/
theorem mem_schmidtPartitionLanguage_iff (I : SchmidtPartitionInstance) :
    I ∈ schmidtPartitionLanguage ↔ I.IsWellFormed ∧ ∃ E : Finset (Fin I.dims.length),
      I.target ≤ (∏ i ∈ E, I.dims[i]) ∧ I.target ≤ (∏ i ∈ Eᶜ, I.dims[i]) := by rfl

/-- Maximum achievable bipartite Schmidt rank across all bipartitions of subsystem dimensions
`ds`. -/
def maxBipartitionSchmidtRank (ds : List ℕ) : ℕ :=
  Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset (Fin ds.length) ↦
    min (∏ i ∈ E, ds[i]) (∏ i ∈ Eᶜ, ds[i])

/-- Definitional expansion of `maxBipartitionSchmidtRank`. -/
theorem maxBipartitionSchmidtRank_def (ds : List ℕ) :
    maxBipartitionSchmidtRank ds =
      Finset.univ.sup' ⟨∅, Finset.mem_univ ∅⟩ fun E : Finset (Fin ds.length) ↦
        min (∏ i ∈ E, ds[i]) (∏ i ∈ Eᶜ, ds[i]) := by rfl

/-- Threshold characterization of `schmidtPartitionLanguage` via `maxBipartitionSchmidtRank`. -/
theorem mem_schmidtPartitionLanguage_iff_le_maxBipartitionSchmidtRank
    (I : SchmidtPartitionInstance) :
    I ∈ schmidtPartitionLanguage ↔
      I.IsWellFormed ∧ I.target ≤ maxBipartitionSchmidtRank I.dims := by
  rw [mem_schmidtPartitionLanguage_iff, maxBipartitionSchmidtRank_def]
  refine and_congr_right fun _ ↦ ⟨fun ⟨E, h₁, h₂⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (le_min h₁ h₂).trans (Finset.le_sup' (fun F : Finset (Fin I.dims.length) ↦
      min (∏ i ∈ F, I.dims[i]) (∏ i ∈ Fᶜ, I.dims[i])) (Finset.mem_univ E))
  · obtain ⟨E, _, hE⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.mem_univ ∅⟩
      (fun F : Finset (Fin I.dims.length) ↦ min (∏ i ∈ F, I.dims[i]) (∏ i ∈ Fᶜ, I.dims[i]))
    rw [hE] at h; exact ⟨E, le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩

/-- Concrete positive witness instance `dims = [2, 3, 6], target = 6`. -/
def yesWitnessSchmidtPartition : SchmidtPartitionInstance := ⟨[2, 3, 6], 6⟩

/-- Concrete negative witness instance `dims = [2, 3, 5], target = 6`. -/
def noWitnessSchmidtPartition : SchmidtPartitionInstance := ⟨[2, 3, 5], 6⟩

/-- `yesWitnessSchmidtPartition` belongs to `schmidtPartitionLanguage`. -/
theorem yesWitnessSchmidtPartition_mem :
    yesWitnessSchmidtPartition ∈ schmidtPartitionLanguage := by
  rw [mem_schmidtPartitionLanguage_iff]
  refine ⟨⟨by decide, by decide⟩, {⟨0, by decide⟩, ⟨1, by decide⟩}, ?_, ?_⟩ <;> decide

/-- `noWitnessSchmidtPartition` does not belong to `schmidtPartitionLanguage`. -/
theorem noWitnessSchmidtPartition_not_mem :
    noWitnessSchmidtPartition ∉ schmidtPartitionLanguage := by
  rw [mem_schmidtPartitionLanguage_iff_le_maxBipartitionSchmidtRank]
  intro ⟨_, h⟩
  have hlt : maxBipartitionSchmidtRank [2, 3, 5] < 6 := by
    rw [maxBipartitionSchmidtRank_def]; decide
  change 6 ≤ maxBipartitionSchmidtRank [2, 3, 5] at h; omega

/-! ### 2. Quantum Schmidt-rank equivalence bridge -/

private lemma card_partitionPartIdx (ds : List ℕ) (π : Fin ds.length → Fin 2) (p : Fin 2) :
    Fintype.card (PartitionPartIdx (fun j ↦ ds[j]) π p) =
      ∏ i ∈ Finset.univ.filter (fun j ↦ π j = p), ds[i] := by
  rw [Fintype.card_pi]; simp only [Fintype.card_fin]
  exact (Finset.prod_subtype (Finset.univ.filter fun j ↦ π j = p)
    (fun _ ↦ by simp) (fun j ↦ ds[j])).symm

private lemma card_le_of_isOrthonormalVecFamily {K : ℕ} {α : Type*} [Fintype α]
    (u : Fin K → α → ℂ) (hu : IsOrthonormalVecFamily u) : K ≤ Fintype.card α := by
  have horth := (isOrthonormalVecFamily_iff_orthonormal u).mp hu
  simpa [Fintype.card_fin, finrank_euclideanSpace] using
    horth.linearIndependent.fintype_card_le_finrank

/-- Exact equivalence between existence of a normalized multipartite state of bipartite Schmidt
rank `K` under some bipartition `π : Fin ds.length → Fin 2` and existence of a subset `E` whose
side dimension products both reach `K`. -/
theorem exists_bipartition_hasPartitionedSchmidtDecomp_iff
    (ds : List ℕ) (K : ℕ) (hK : 1 ≤ K) :
    (∃ π : Fin ds.length → Fin 2, ∃ ψ : (∀ j : Fin ds.length, Fin ds[j]) → ℂ,
      IsNormalizedVec ψ ∧ HasPartitionedSchmidtDecompOfRank π ψ K) ↔
    ∃ E : Finset (Fin ds.length), K ≤ (∏ i ∈ E, ds[i]) ∧ K ≤ (∏ i ∈ Eᶜ, ds[i]) := by
  constructor
  · rintro ⟨π, ψ, _, hdecomp⟩
    rw [hasPartitionedSchmidtDecompOfRank_iff] at hdecomp
    obtain ⟨_, u, _, horth, _⟩ := hdecomp
    let E : Finset (Fin ds.length) := Finset.univ.filter fun j ↦ π j = 0
    have hEc : Eᶜ = Finset.univ.filter fun j ↦ π j = 1 := by
      ext j; simp only [E, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases (by omega : (π j).1 = 0 ∨ (π j).1 = 1) with h | h <;> simp [Fin.ext_iff, h]
    exact ⟨E,
      (card_le_of_isOrthonormalVecFamily (u 0) (horth 0)).trans_eq (card_partitionPartIdx ds π 0),
      (card_le_of_isOrthonormalVecFamily (u 1) (horth 1)).trans_eq
        ((card_partitionPartIdx ds π 1).trans (by rw [hEc]))⟩
  · rintro ⟨E, hE0, hE1⟩
    let π : Fin ds.length → Fin 2 := fun j ↦ if j ∈ E then 0 else 1
    have hflt0 : Finset.univ.filter (fun j ↦ π j = 0) = E := by
      ext j; simp only [π, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp_all
    have hflt1 : Finset.univ.filter (fun j ↦ π j = 1) = Eᶜ := by
      ext j; simp only [π, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      split_ifs <;> simp_all
    have hcard : ∀ p : Fin 2, K ≤ Fintype.card (PartitionPartIdx (fun j ↦ ds[j]) π p) := by
      intro p; rw [card_partitionPartIdx]
      rcases (by fin_cases p <;> simp : p = 0 ∨ p = 1) with rfl | rfl <;>
        [rwa [hflt0]; rwa [hflt1]]
    let ep (p : Fin 2) (l : Fin K) : PartitionPartIdx (fun j ↦ ds[j]) π p :=
      (Fintype.equivFin _).symm ⟨l.1, lt_of_lt_of_le l.2 (hcard p)⟩
    have hep_inj : ∀ p l₁ l₂, ep p l₁ = ep p l₂ ↔ l₁ = l₂ := fun p l₁ l₂ ↦ by
      simp only [ep, Equiv.apply_eq_iff_eq, Fin.ext_iff]
    let u (p : Fin 2) (l : Fin K) (x : PartitionPartIdx (fun j ↦ ds[j]) π p) : ℂ :=
      if x = ep p l then 1 else 0
    let lam : Fin K → ℝ := fun _ ↦ 1 / Real.sqrt K
    let ψ : (∀ j : Fin ds.length, Fin ds[j]) → ℂ := fun g ↦
      ∑ l : Fin K, (lam l : ℂ) *
        ∏ p : Fin 2, u p l ((partitionEquiv (fun j ↦ ds[j]) π).symm g p)
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    refine ⟨π, ψ, ?_, ?_⟩
    · rw [isNormalizedVec_iff, stateNormSq_apply,
        ← Equiv.sum_comp (partitionEquiv (fun j ↦ ds[j]) π) (fun g ↦ ‖ψ g‖ ^ 2)]
      have hterm : ∀ f : ∀ p : Fin 2, PartitionPartIdx (fun j ↦ ds[j]) π p,
          ‖ψ (partitionEquiv (fun j ↦ ds[j]) π f)‖ ^ 2 =
            ∑ l : Fin K, if (f 0 = ep 0 l ∧ f 1 = ep 1 l) then (lam l) ^ 2 else 0 := fun f ↦ by
        simp only [ψ, Equiv.symm_apply_apply]
        by_cases hex : ∃ l₀ : Fin K, f 0 = ep 0 l₀ ∧ f 1 = ep 1 l₀
        · obtain ⟨l₀, hl0, hl1⟩ := hex
          have huniq (l : Fin K) : (∏ p : Fin 2, u p l (f p)) = if l = l₀ then 1 else 0 := by
            rw [Fin.prod_univ_two]; by_cases hll : l = l₀
            · subst hll; simp [u, hl0, hl1]
            · have : f 0 ≠ ep 0 l := fun h ↦ hll ((hep_inj 0 l l₀).mp (h.symm.trans hl0))
              simp [u, this, hll]
          have hsum_r : (∑ l : Fin K,
              if (f 0 = ep 0 l ∧ f 1 = ep 1 l) then (lam l) ^ 2 else 0) = (lam l₀) ^ 2 := by
            rw [Finset.sum_eq_single l₀ (fun l _ hne ↦ by
              simp [show f 0 ≠ ep 0 l from fun h ↦ hne ((hep_inj 0 l l₀).mp (h.symm.trans hl0))])
              (fun hm ↦ absurd (Finset.mem_univ l₀) hm)]; simp [hl0, hl1]
          simp [huniq, hsum_r, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · push Not at hex
          have hz (l : Fin K) : (∏ p : Fin 2, u p l (f p)) = 0 := by
            rw [Fin.prod_univ_two]
            by_cases h0 : f 0 = ep 0 l <;> simp [u, h0, hex l]
          have hr : (∑ l : Fin K,
              if (f 0 = ep 0 l ∧ f 1 = ep 1 l) then (lam l) ^ 2 else 0) = 0 :=
            Finset.sum_eq_zero fun l _ ↦ by by_cases h0 : f 0 = ep 0 l <;> simp [h0, hex l]
          simp [hz, hr]
      simp_rw [hterm]; rw [Finset.sum_comm]
      have hinner (l : Fin K) : (∑ f : ∀ p : Fin 2, PartitionPartIdx (fun j ↦ ds[j]) π p,
          if (f 0 = ep 0 l ∧ f 1 = ep 1 l) then (lam l) ^ 2 else 0) = (lam l) ^ 2 := by
        rw [Finset.sum_eq_single (fun p ↦ ep p l) (fun f _ hne ↦ by
          simp [show ¬ (f 0 = ep 0 l ∧ f 1 = ep 1 l) from fun ⟨h0, h1⟩ ↦
            hne (funext fun p ↦ by fin_cases p <;> assumption)])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
      simp_rw [hinner]; simp only [lam, one_div, inv_pow, Real.sq_sqrt hKpos.le,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
    · rw [hasPartitionedSchmidtDecompOfRank_iff]
      refine ⟨lam, u, fun _ ↦ one_div_pos.mpr (Real.sqrt_pos.mpr hKpos), fun p ↦ ?_, fun f ↦ ?_⟩
      · rw [isOrthonormalVecFamily_iff]; intro a b; simp only [dotProduct, Pi.star_apply, u]
        rw [Finset.sum_eq_single (ep p a) (fun x _ hx ↦ by simp [hx])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        by_cases hab : a = b
        · subst hab; simp
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), star_one, one_mul,
            ite_eq_right_iff.mpr (fun h ↦ absurd ((hep_inj p a b).mp h) hab),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
      · simp only [ψ, Equiv.symm_apply_apply]

/-! ### 3. Chebyshev prime upper bound -/

/-- Effective quadratic upper bound on the `k`-th prime `Nat.nth Nat.Prime k ≤ 16 * (k + 1) ^ 2`
derived from `Chebyshev.pi_ge_of_four_le`. -/
theorem nth_prime_le (k : ℕ) : Nat.nth Nat.Prime k ≤ 16 * (k + 1) ^ 2 := by
  let m : ℕ := k + 1; let n : ℕ := 16 * m ^ 2
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hn4 : 4 ≤ n := by have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega); omega
  have hlog2_lb : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have hexp := Real.add_one_le_exp (-((1 : ℝ) / 2)); rw [Real.exp_neg] at hexp
    have h2 : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
      rw [le_inv_comm₀ (by positivity) (Real.exp_pos _)] at *; linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h2
  have hlogm_ub : Real.log m ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogn_ub : Real.log n ≤ 2 * (m : ℝ) + 2 := by
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ 4 * (m : ℝ) ^ 2 := by simp [n]; ring
    rw [hn_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hkey : (m : ℝ) ≤ (n : ℝ) * Real.log 2 / Real.log n := by
    rw [le_div_iff₀ hlogn_pos]
    have h1 := mul_le_mul_of_nonneg_left hlogn_ub (by linarith : (0 : ℝ) ≤ m)
    have h2 : (m : ℝ) * (2 * (m : ℝ) + 2) ≤ 8 * (m : ℝ) ^ 2 := by nlinarith
    have h3 : 8 * (m : ℝ) ^ 2 = (n : ℝ) * (1 / 2) := by simp [n]; ring
    have h4 := mul_le_mul_of_nonneg_left hlog2_lb (by positivity : (0 : ℝ) ≤ n)
    linarith
  have hpi_nat : k + 1 ≤ Nat.primeCounting n := by
    exact_mod_cast hkey.trans (Chebyshev.pi_ge_of_four_le hn4)
  have hcnt : k < Nat.count Nat.Prime (n + 1) := by
    change k < Nat.primeCounting' (n + 1)
    rw [← Nat.primeCounting_eq_primeCounting'_succ]; omega
  exact Nat.lt_succ_iff.mp (Nat.nth_lt_of_lt_count hcnt)

end Papers.arxiv_2411_02473
