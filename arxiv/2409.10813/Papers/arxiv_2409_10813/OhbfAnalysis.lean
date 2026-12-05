module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Sedghighadikolaei, Attila A Yavuz,
   "Fast and Post-Quantum Authentication for Real-time Next Generation Networks with Bloom
   Filter", arXiv:2409.10813, https://arxiv.org/abs/2409.10813. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10813.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Hash Bloom Filter Analysis and Parameter Selection (`arXiv:2409.10813`)

This module proves the mathematical foundations of the One-Hash Bloom Filter (`OHBF`) used in
`TVPD-HORS` (Sections III and IV.B of `arXiv:2409.10813`), including the Chinese Remainder Theorem
residue bijection, the exact false positive probability under uniform hashes, the analytical
comparison with Equation (1) (`eq:placeholder`, `main.tex:436-439`), verification of the concrete
32-bit parameter selection (`main.tex:443-447`), and the exact weak-message distinct-index
probability (`main.tex:587`).

## Main definitions

* `Papers.arxiv_2409_10813.ohbfModulus`, `ohbfResidueEquiv`: the product modulus
  `∏ j, n_j` and CRT bijection `Fin (∏ j, n_j) ≃ ∀ j, Fin (n_j)`.
* `Papers.arxiv_2409_10813.exactOhbfFpp`, `eq1OhbfFpp`: exact uniform-hash false positive
  probability `∏ j, (1 - (1 - 1/n_j)^t)` and the paper's Equation (1) expression
  `(1 - (∏ j, exp(-t/n_j))^(1/p))^p`.
* `Papers.arxiv_2409_10813.sec32Partitions`, `sec32OhbfParams`: the concrete 8-partition 32-bit
  parameter set `[971, 977, 983, 991, 997, 1009, 1013, 1019]` from Section IV.B.

## Main results

* `Papers.arxiv_2409_10813.coe_succProbability_ohbfUniformFppGame`: exact uniform-hash `OHBF`
  false positive probability equals `exactOhbfFpp t P`.
* `Papers.arxiv_2409_10813.eq1OhbfFpp_eq_exp_mean`, `prod_one_sub_exp_le_eq1OhbfFpp`,
  `prod_one_sub_exp_le_exactOhbfFpp`, `exactOhbfFpp_le_exp_mean_pred`,
  `exactOhbfFpp_le_prod_div`: exact Jensen/concavity and sandwich inequalities connecting
  `exactOhbfFpp` and Equation (1).
* `Papers.arxiv_2409_10813.sec32_total_bits`, `sec32_hors_security`, `sec32_eq1OhbfFpp_lt`,
  `sec32_exactOhbfFpp_lt`: verification of the 995-byte, 32-bit HORS security, and `< 2^{-32}`
  false positive probability claims in Section IV.B.
* `Papers.arxiv_2409_10813.coe_succProbability_distinctIndices`: exact probability
  `t.descFactorial k / t^k` that `k` uniform draws in `Fin t` are pairwise distinct.
-/

public section

namespace Papers.arxiv_2409_10813

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Chinese Remainder Theorem bijection for `OHBF` partitions -/

/-- Product modulus `M = ∏_{j=1}^p n_j` of an `OHBF` parameter set. -/
def ohbfModulus (P : OhbfParams) : ℕ :=
  ∏ j : Fin P.p, P.partSize j

/-- The product modulus `∏ j, n_j` is strictly positive. -/
theorem ohbfModulus_pos (P : OhbfParams) : 0 < ohbfModulus P :=
  Finset.prod_pos fun j _ => P.partSize_pos j

/-- Each partition size divides the product modulus `ohbfModulus P`. -/
theorem partSize_dvd_ohbfModulus (P : OhbfParams) (j : Fin P.p) :
    P.partSize j ∣ ohbfModulus P :=
  Finset.dvd_prod_of_mem P.partSize (Finset.mem_univ j)

/-- Residue projection `x ↦ (x mod n_1, ..., x mod n_p)`. -/
def ohbfResidueMap (P : OhbfParams) (x : Fin (ohbfModulus P)) :
    ∀ j : Fin P.p, Fin (P.partSize j) :=
  fun j => ⟨x.val % P.partSize j, Nat.mod_lt _ (P.partSize_pos j)⟩

private theorem nat_prod_dvd_of_coprime {ι : Type*} {s : Finset ι}
    {f : ι → ℕ} {m : ℕ} (hcop : Set.Pairwise (s : Set ι) fun i j => Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ m) : (∏ i ∈ s, f i) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : f a ∣ m := hdvd a (Finset.mem_insert_self a t)
    have ht_dvd : (∏ i ∈ t, f i) ∣ m :=
      ih (hcop.mono (Finset.coe_subset.2 (Finset.subset_insert a t)))
        (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ t, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd

private theorem ohbfResidueMap_injective (P : OhbfParams) :
    Function.Injective (ohbfResidueMap P) := by
  intro x y hxy
  have hmod : ∀ j : Fin P.p, x.val ≡ y.val [MOD P.partSize j] := by
    intro j
    have hj := congrFun hxy j
    exact congrArg Fin.val hj
  have hsub_zero : ∀ a b : Fin (ohbfModulus P),
      (∀ j : Fin P.p, a.val ≡ b.val [MOD P.partSize j]) → b.val ≤ a.val → a.val = b.val := by
    intro a b hab hle
    have hdvd : ∀ j ∈ (Finset.univ : Finset (Fin P.p)), P.partSize j ∣ a.val - b.val := by
      intro j _
      exact (Nat.modEq_iff_dvd' hle).1 (hab j).symm
    have hprod : ohbfModulus P ∣ a.val - b.val :=
      nat_prod_dvd_of_coprime (fun i _ j _ hij => P.coprime hij) hdvd
    have hlt : a.val - b.val < ohbfModulus P := lt_of_le_of_lt (Nat.sub_le _ _) a.isLt
    have hzero : a.val - b.val = 0 := Nat.eq_zero_of_dvd_of_lt hprod hlt
    omega
  apply Fin.ext
  rcases le_total x.val y.val with hle | hle
  · exact (hsub_zero y x (fun j => (hmod j).symm) hle).symm
  · exact hsub_zero x y hmod hle

/-- Pairwise coprimality of partition sizes (`gcd(n_i, n_j) = 1`) makes the residue projection
`x ↦ (x mod n_1, ..., x mod n_p)` a bijection `Fin (∏ n_j) ≃ ∀ j, Fin (n_j)` (CRT). -/
noncomputable def ohbfResidueEquiv (P : OhbfParams) :
    Fin (ohbfModulus P) ≃ ∀ j : Fin P.p, Fin (P.partSize j) :=
  Equiv.ofBijective (ohbfResidueMap P) <|
    (Fintype.bijective_iff_injective_and_card (ohbfResidueMap P)).2
      ⟨ohbfResidueMap_injective P, by rw [Fintype.card_fin, Fintype.card_pi]; simp [ohbfModulus]⟩

/-- Action of `ohbfResidueEquiv` on coordinates. -/
theorem ohbfResidueEquiv_apply_val (P : OhbfParams) (x : Fin (ohbfModulus P)) (j : Fin P.p) :
    (ohbfResidueEquiv P x j).val = x.val % P.partSize j := by
  rfl

/-! ### Exact false positive probability of `OHBF` under uniform hashes -/

/-- Exact false positive probability `∏_{j=1}^p (1 - (1 - 1 / n_j)^t)` of an `OHBF` after
inserting `t` independent uniformly hashed elements into pairwise-coprime partitions. -/
noncomputable def exactOhbfFpp (t : ℕ) (P : OhbfParams) : ℝ :=
  ∏ j : Fin P.p, (1 - (1 - 1 / (P.partSize j : ℝ)) ^ t)

/-- False-positive indicator for `t` hash values `xs` and a fresh query hash `y` in
`Fin (ohbfModulus P)`. -/
def ohbfFalsePositiveEvent (t : ℕ) (P : OhbfParams)
    (pair : (Fin t → Fin (ohbfModulus P)) × Fin (ohbfModulus P)) : Bool :=
  ohbfCheck Fin.val (ohbfInsertFin P Fin.val pair.1) pair.2

/-- Uniform-hash `OHBF` false-positive experiment: draw `t` inserted hashes and one fresh query
hash uniformly and independently from `Fin (ohbfModulus P)`. -/
noncomputable def ohbfUniformFppGame (t : ℕ) (P : OhbfParams) : Game :=
  let _ : Nonempty (Fin (ohbfModulus P)) := ⟨⟨0, ohbfModulus_pos P⟩⟩
  (PMF.uniformOfFintype ((Fin t → Fin (ohbfModulus P)) × Fin (ohbfModulus P))).map
    (ohbfFalsePositiveEvent t P)

private theorem card_singlePartition_hit (t m : ℕ) (hm : 0 < m) :
    (Fintype.card {p : (Fin t → Fin m) × Fin m // ∃ i : Fin t, p.1 i = p.2} : ℝ) /
      (Fintype.card ((Fin t → Fin m) × Fin m) : ℝ) =
      1 - (1 - 1 / (m : ℝ)) ^ t := by
  have hmiss_equiv :
      {p : (Fin t → Fin m) × Fin m // ¬ ∃ i : Fin t, p.1 i = p.2} ≃
        Σ y : Fin m, Fin t → {x : Fin m // x ≠ y} :=
    { toFun := fun ⟨⟨xs, y⟩, h⟩ =>
        ⟨y, fun i => ⟨xs i, fun hxy => h ⟨i, hxy⟩⟩⟩
      invFun := fun ⟨y, f⟩ =>
        ⟨⟨fun i => (f i).1, y⟩, fun ⟨i, hi⟩ => (f i).2 hi⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have hmiss_card :
      Fintype.card {p : (Fin t → Fin m) × Fin m // ¬ ∃ i : Fin t, p.1 i = p.2} =
        m * (m - 1) ^ t := by
    rw [Fintype.card_congr hmiss_equiv, Fintype.card_sigma]
    simp only [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have htotal : Fintype.card ((Fin t → Fin m) × Fin m) = m ^ t * m := by
    simp [Fintype.card_prod]
  have hsum :
      Fintype.card {p : (Fin t → Fin m) × Fin m // ∃ i : Fin t, p.1 i = p.2} +
        Fintype.card {p : (Fin t → Fin m) × Fin m // ¬ ∃ i : Fin t, p.1 i = p.2} =
        Fintype.card ((Fin t → Fin m) × Fin m) := by
    simp only [Fintype.card_subtype]
    exact Finset.card_filter_add_card_filter_not _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hhit_real :
      (Fintype.card {p : (Fin t → Fin m) × Fin m // ∃ i : Fin t, p.1 i = p.2} : ℝ) =
        (m : ℝ) ^ t * (m : ℝ) - (m : ℝ) * ((m : ℝ) - 1) ^ t := by
    have hcast :
        (Fintype.card {p : (Fin t → Fin m) × Fin m // ∃ i : Fin t, p.1 i = p.2} : ℝ) +
          (m * (m - 1) ^ t : ℕ) = (m ^ t * m : ℕ) := by
      exact_mod_cast (hmiss_card ▸ htotal ▸ hsum)
    have hsub_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hm), Nat.cast_one]
    push_cast [hsub_cast] at hcast
    linarith
  rw [hhit_real, htotal]
  push_cast
  have hsub_div : (1 : ℝ) - 1 / (m : ℝ) = ((m : ℝ) - 1) / (m : ℝ) := by
    field_simp
  rw [hsub_div, div_pow]
  field_simp

private theorem coe_succProbability_map_uniformOfFintype {α : Type*} [Fintype α] [Nonempty α]
    (f : α → Bool) :
    (Game.succProbability ((PMF.uniformOfFintype α).map f) : ℝ) =
      (Fintype.card {a : α // f a = true} : ℝ) / (Fintype.card α : ℝ) := by
  have hval : ((PMF.uniformOfFintype α).map f) true =
      (Fintype.card {a : α // f a = true} : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply]
    have hsum :
        (∑ a : α, if true = f a then (Fintype.card α : ℝ≥0∞)⁻¹ else 0) =
          (Finset.univ.filter (fun a : α => f a = true)).card * (Fintype.card α : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfilt : Finset.univ.filter (fun a : α => true = f a) =
          Finset.univ.filter (fun a : α => f a = true) :=
        Finset.filter_congr fun _ _ => eq_comm
      rw [hfilt]
    rw [hsum, div_eq_mul_inv, Fintype.card_subtype]
  simp only [Game.succProbability, hval, ENNReal.coe_toNNReal_eq_toReal,
    ENNReal.toReal_div, ENNReal.toReal_natCast]

/-- Exact uniform-hash false positive probability of `OHBF`: under pairwise coprime partition
sizes `n_1, ..., n_p`, sampling `t` inserted hashes and a fresh query hash independently and
uniformly from `Fin (∏ n_j)` yields false positive probability
`∏_{j=1}^p (1 - (1 - 1 / n_j)^t)`. -/
theorem coe_succProbability_ohbfUniformFppGame (t : ℕ) (P : OhbfParams) :
    ((ohbfUniformFppGame t P).succProbability : ℝ) = exactOhbfFpp t P := by
  let _ : Nonempty (Fin (ohbfModulus P)) := ⟨⟨0, ohbfModulus_pos P⟩⟩
  rw [ohbfUniformFppGame, coe_succProbability_map_uniformOfFintype]
  let e : (Fin t → Fin (ohbfModulus P)) × Fin (ohbfModulus P) ≃
      ∀ j : Fin P.p, (Fin t → Fin (P.partSize j)) × Fin (P.partSize j) :=
    { toFun := fun ⟨xs, y⟩ j => (fun i => ohbfResidueEquiv P (xs i) j, ohbfResidueEquiv P y j)
      invFun := fun r =>
        (fun i => (ohbfResidueEquiv P).symm (fun j => (r j).1 i),
         (ohbfResidueEquiv P).symm (fun j => (r j).2))
      left_inv := fun ⟨xs, y⟩ => by
        ext i
        · simp
        · simp
      right_inv := fun r => by
        funext j
        ext i
        · simp
        · simp }
  have hpred : ∀ pair : (Fin t → Fin (ohbfModulus P)) × Fin (ohbfModulus P),
      ohbfFalsePositiveEvent t P pair = true ↔
        ∀ j : Fin P.p, ∃ i : Fin t, (e pair j).1 i = (e pair j).2 := by
    intro ⟨xs, y⟩
    rw [ohbfFalsePositiveEvent, ohbfCheck_insertFin_iff]
    refine forall_congr' fun j => exists_congr fun i => ?_
    simp only [e, Equiv.coe_fn_mk, Fin.ext_iff, ohbfResidueEquiv_apply_val]
  have hsub_equiv :
      {pair : (Fin t → Fin (ohbfModulus P)) × Fin (ohbfModulus P) //
          ohbfFalsePositiveEvent t P pair = true} ≃
        ∀ j : Fin P.p,
          {p : (Fin t → Fin (P.partSize j)) × Fin (P.partSize j) // ∃ i : Fin t, p.1 i = p.2} :=
    { toFun := fun ⟨pair, h⟩ j => ⟨e pair j, (hpred pair).1 h j⟩
      invFun := fun f =>
        ⟨e.symm (fun j => (f j).1), (hpred _).2 (fun j => by
          simpa only [Equiv.apply_symm_apply] using (f j).2)⟩
      left_inv := fun ⟨pair, _⟩ => by
        apply Subtype.ext
        exact e.symm_apply_apply pair
      right_inv := fun f => by
        funext j
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply] }
  rw [Fintype.card_congr hsub_equiv, Fintype.card_congr e, Fintype.card_pi, Fintype.card_pi]
  push_cast [Finset.prod_div_distrib]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact card_singlePartition_hit t (P.partSize j) (P.partSize_pos j)

/-- Product factorization of `PMF.uniformOfFintype` on a finite product type `α × β`. -/
theorem uniformOfFintype_prod {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype α).bind fun a =>
        (PMF.uniformOfFintype β).map fun b => (a, b) := by
  classical
  ext ⟨a, b⟩
  simp only [PMF.uniformOfFintype_apply, PMF.bind_apply, PMF.map_apply, tsum_fintype,
    Fintype.card_prod, Nat.cast_mul, Prod.mk.injEq]
  have ha0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hat : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl ha0) (Or.inl hat)]
  have hinner : ∀ x : α,
      (∑ y : β, if a = x ∧ b = y then (Fintype.card β : ℝ≥0∞)⁻¹ else 0) =
        if a = x then (Fintype.card β : ℝ≥0∞)⁻¹ else 0 := by
    intro x
    by_cases hax : a = x
    · simp [hax]
    · simp [hax]
  simp [hinner]

/-- Sequential `bind` form of `ohbfUniformFppGame`: sample `t` uniform hashes `xs : Fin t → Fin M`
and a fresh uniform query `y : Fin M`, and check membership of `y` in `ohbfInsertFin P Fin.val xs`.
-/
theorem ohbfUniformFppGame_eq_bind (t : ℕ) (P : OhbfParams) :
    let _ : Nonempty (Fin (ohbfModulus P)) := ⟨⟨0, ohbfModulus_pos P⟩⟩
    ohbfUniformFppGame t P =
      (PMF.uniformOfFintype (Fin t → Fin (ohbfModulus P))).bind fun xs =>
        (PMF.uniformOfFintype (Fin (ohbfModulus P))).bind fun y =>
          PMF.pure (ohbfCheck Fin.val (ohbfInsertFin P Fin.val xs) y) := by
  let _ : Nonempty (Fin (ohbfModulus P)) := ⟨⟨0, ohbfModulus_pos P⟩⟩
  rw [ohbfUniformFppGame, uniformOfFintype_prod, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun xs => ?_)
  rw [PMF.map_comp]
  rfl

/-- `exactOhbfFpp` is monotone in the number of inserted elements `m ≤ t`. -/
theorem exactOhbfFpp_mono {m t : ℕ} (hmt : m ≤ t) (P : OhbfParams) :
    exactOhbfFpp m P ≤ exactOhbfFpp t P := by
  unfold exactOhbfFpp
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · have hge1 : (1 : ℝ) ≤ P.partSize j := by exact_mod_cast P.partSize_pos j
    have hnn : 0 ≤ 1 - 1 / (P.partSize j : ℝ) := by
      have : 1 / (P.partSize j : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
      linarith
    have hle1 : 1 - 1 / (P.partSize j : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (P.partSize j : ℝ) := by positivity
      linarith
    linarith [pow_le_one₀ hnn hle1 (n := m)]
  · have hge1 : (1 : ℝ) ≤ P.partSize j := by exact_mod_cast P.partSize_pos j
    have hnn : 0 ≤ 1 - 1 / (P.partSize j : ℝ) := by
      have : 1 / (P.partSize j : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
      linarith
    have hle1 : 1 - 1 / (P.partSize j : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (P.partSize j : ℝ) := by positivity
      linarith
    linarith [pow_le_pow_of_le_one hnn hle1 hmt]

/-! ### Equation (1) (`eq:placeholder`, `main.tex:436-439`) and analytical bounds -/

/-- Equation (1) (`eq:placeholder`, `main.tex:436-439`, adapted with `t` elements and `p`
partitions of sizes `n_1, ..., n_p`, `main.tex:441`):
`fpp = (1 - (∏_{j=1}^p exp(-t / n_j))^(1/p))^p`. -/
noncomputable def eq1OhbfFpp (t : ℕ) (P : OhbfParams) : ℝ :=
  (1 - (∏ j : Fin P.p, Real.exp (-(t : ℝ) / P.partSize j)) ^ (1 / (P.p : ℝ))) ^ P.p

/-- Algebraic simplification of Equation (1) in terms of the arithmetic mean of `1 / n_j`. -/
theorem eq1OhbfFpp_eq_exp_mean (t : ℕ) (P : OhbfParams) (hp : 0 < P.p) :
    eq1OhbfFpp t P =
      (1 - Real.exp (-(t : ℝ) / P.p * ∑ j : Fin P.p, (1 : ℝ) / P.partSize j)) ^ P.p := by
  unfold eq1OhbfFpp
  have hprod :
      (∏ j : Fin P.p, Real.exp (-(t : ℝ) / P.partSize j)) =
        Real.exp (∑ j : Fin P.p, (-(t : ℝ) / P.partSize j)) :=
    (Real.exp_sum Finset.univ (fun j : Fin P.p => -(t : ℝ) / P.partSize j)).symm
  rw [hprod, ← Real.exp_mul]
  congr 3
  have hp_ne : (P.p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

private theorem concaveOn_log_one_sub_exp :
    ConcaveOn ℝ (Set.Iio (0 : ℝ)) (fun u => Real.log (1 - Real.exp u)) := by
  have h1 : ∀ u ∈ Set.Iio (0 : ℝ), 0 < 1 - Real.exp u := fun u hu => by
    have : Real.exp u < 1 := Real.exp_lt_one_iff.2 hu
    linarith
  have hd1 : ∀ u ∈ Set.Iio (0 : ℝ),
      HasDerivAt (fun x => Real.log (1 - Real.exp x)) (-Real.exp u / (1 - Real.exp u)) u := by
    intro u hu
    have hne : 1 - Real.exp u ≠ 0 := (h1 u hu).ne'
    have hsub : HasDerivAt (fun x => 1 - Real.exp x) (-Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_sub 1
    exact hsub.log hne
  have hd2 : ∀ u ∈ Set.Iio (0 : ℝ),
      HasDerivAt (fun x => -Real.exp x / (1 - Real.exp x))
        (-Real.exp u / (1 - Real.exp u) ^ 2) u := by
    intro u hu
    have hne : 1 - Real.exp u ≠ 0 := (h1 u hu).ne'
    have hnum : HasDerivAt (fun x => -Real.exp x) (-Real.exp u) u :=
      (Real.hasDerivAt_exp u).neg
    have hden : HasDerivAt (fun x => 1 - Real.exp x) (-Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_sub 1
    convert hnum.div hden hne using 1
    ring
  have hderiv_eq : Set.EqOn (deriv (fun x => Real.log (1 - Real.exp x)))
      (fun x => -Real.exp x / (1 - Real.exp x)) (Set.Iio 0) :=
    fun u hu => (hd1 u hu).deriv
  have hderiv2_eq : Set.EqOn (deriv^[2] (fun x => Real.log (1 - Real.exp x)))
      (fun x => -Real.exp x / (1 - Real.exp x) ^ 2) (Set.Iio 0) := by
    intro u hu
    change deriv (deriv (fun x => Real.log (1 - Real.exp x))) u = _
    have hnhds : Set.Iio (0 : ℝ) ∈ nhds u := Iio_mem_nhds hu
    rw [Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem hnhds hderiv_eq)]
    exact (hd2 u hu).deriv
  refine concaveOn_of_deriv2_nonpos (convex_Iio 0) ?_ ?_ ?_ ?_
  · exact fun u hu => (hd1 u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Iio] at hu
    exact (hd1 u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Iio] at hu
    have hnhds : Set.Iio (0 : ℝ) ∈ nhds u := Iio_mem_nhds hu
    exact ((hd2 u hu).differentiableAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hnhds hderiv_eq)).differentiableWithinAt
  · intro u hu
    rw [interior_Iio] at hu
    rw [hderiv2_eq hu]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.exp_nonneg u)) (sq_nonneg _)

/-- Concavity (Jensen) upper bound behind Equation (1):
`∏_{j=1}^p (1 - exp(-t / n_j)) ≤ (1 - (∏_{j=1}^p exp(-t / n_j))^(1/p))^p`. -/
theorem prod_one_sub_exp_le_eq1OhbfFpp (t : ℕ) (P : OhbfParams) (hp : 0 < P.p) (ht : 0 < t) :
    ∏ j : Fin P.p, (1 - Real.exp (-(t : ℝ) / P.partSize j)) ≤ eq1OhbfFpp t P := by
  have hp_pos : (0 : ℝ) < P.p := Nat.cast_pos.mpr hp
  have hp_ne : (P.p : ℝ) ≠ 0 := hp_pos.ne'
  have hu_neg : ∀ j : Fin P.p, -(t : ℝ) / P.partSize j < 0 := fun j =>
    div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr ht))
      (Nat.cast_pos.mpr (P.partSize_pos j))
  have h1_pos : ∀ j : Fin P.p, 0 < 1 - Real.exp (-(t : ℝ) / P.partSize j) := fun j => by
    have : Real.exp (-(t : ℝ) / P.partSize j) < 1 := Real.exp_lt_one_iff.2 (hu_neg j)
    linarith
  have hjensen := concaveOn_log_one_sub_exp.le_map_sum
    (t := Finset.univ)
    (w := fun _ : Fin P.p => (1 : ℝ) / P.p)
    (p := fun j : Fin P.p => -(t : ℝ) / P.partSize j)
    (fun _ _ => by positivity)
    (by simp [hp_ne])
    (fun j _ => hu_neg j)
  have hmean_eq :
      ∑ j : Fin P.p, ((1 : ℝ) / P.p) • (-(t : ℝ) / P.partSize j) =
        -(t : ℝ) / P.p * ∑ j : Fin P.p, (1 : ℝ) / P.partSize j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_eq_mul]
    ring
  rw [hmean_eq] at hjensen
  have hsum_log :
      ∑ j : Fin P.p, ((1 : ℝ) / P.p) • Real.log (1 - Real.exp (-(t : ℝ) / P.partSize j)) =
        (1 / (P.p : ℝ)) * Real.log (∏ j : Fin P.p, (1 - Real.exp (-(t : ℝ) / P.partSize j))) := by
    rw [Real.log_prod (fun j _ => (h1_pos j).ne'), Finset.mul_sum]
    rfl
  rw [hsum_log] at hjensen
  have hlog_le :
      Real.log (∏ j : Fin P.p, (1 - Real.exp (-(t : ℝ) / P.partSize j))) ≤
        (P.p : ℝ) *
          Real.log (1 - Real.exp (-(t : ℝ) / P.p * ∑ j : Fin P.p, (1 : ℝ) / P.partSize j)) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hp_pos.le
    simpa [mul_assoc, hp_ne] using hmul
  have hmean_neg : -(t : ℝ) / P.p * ∑ j : Fin P.p, (1 : ℝ) / P.partSize j < 0 := by
    have hsum_pos : 0 < ∑ j : Fin P.p, (1 : ℝ) / P.partSize j :=
      Finset.sum_pos (fun j _ => div_pos one_pos (Nat.cast_pos.mpr (P.partSize_pos j)))
        ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr ht))
      hp_pos) hsum_pos
  have hrhs_pos :
      0 < 1 - Real.exp (-(t : ℝ) / P.p * ∑ j : Fin P.p, (1 : ℝ) / P.partSize j) := by
    have : Real.exp (-(t : ℝ) / P.p * ∑ j : Fin P.p, (1 : ℝ) / P.partSize j) < 1 :=
      Real.exp_lt_one_iff.2 hmean_neg
    linarith
  have hlhs_pos : 0 < ∏ j : Fin P.p, (1 - Real.exp (-(t : ℝ) / P.partSize j)) :=
    Finset.prod_pos fun j _ => h1_pos j
  rw [eq1OhbfFpp_eq_exp_mean t P hp]
  have hexp := Real.exp_le_exp.2 hlog_le
  rw [Real.exp_log hlhs_pos, Real.exp_nat_mul, Real.exp_log hrhs_pos] at hexp
  exact hexp

/-- Exponential lower bound on the exact `OHBF` false positive probability:
`∏_{j=1}^p (1 - exp(-t / n_j)) ≤ exactOhbfFpp t P`. -/
theorem prod_one_sub_exp_le_exactOhbfFpp (t : ℕ) (P : OhbfParams) :
    ∏ j : Fin P.p, (1 - Real.exp (-(t : ℝ) / P.partSize j)) ≤ exactOhbfFpp t P := by
  unfold exactOhbfFpp
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · have hnonpos : -(t : ℝ) / P.partSize j ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg t)) (Nat.cast_nonneg _)
    have : Real.exp (-(t : ℝ) / P.partSize j) ≤ 1 := Real.exp_le_one_iff.2 hnonpos
    linarith
  · have hstep : 1 - 1 / (P.partSize j : ℝ) ≤ Real.exp (-(1 / (P.partSize j : ℝ))) := by
      have := Real.add_one_le_exp (-(1 / (P.partSize j : ℝ)))
      linarith
    have hnonneg : 0 ≤ 1 - 1 / (P.partSize j : ℝ) := by
      have hge1 : (1 : ℝ) ≤ P.partSize j := by exact_mod_cast P.partSize_pos j
      have : 1 / (P.partSize j : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
      linarith
    have hpow := pow_le_pow_left₀ hnonneg hstep t
    rw [← Real.exp_nat_mul] at hpow
    have harg : (t : ℝ) * -(1 / (P.partSize j : ℝ)) = -(t : ℝ) / P.partSize j := by ring
    rw [harg] at hpow
    linarith

/-- Shifted-partition exponential upper bound on `exactOhbfFpp`: when every partition has size
`n_j ≥ 2`, `exactOhbfFpp t P ≤ ∏_{j=1}^p (1 - exp(-t / (n_j - 1)))`. -/
theorem exactOhbfFpp_le_prod_one_sub_exp_pred (t : ℕ) (P : OhbfParams)
    (hge2 : ∀ j : Fin P.p, 2 ≤ P.partSize j) :
    exactOhbfFpp t P ≤
      ∏ j : Fin P.p, (1 - Real.exp (-(t : ℝ) / ((P.partSize j : ℝ) - 1))) := by
  unfold exactOhbfFpp
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · have hge1 : (1 : ℝ) ≤ P.partSize j := by exact_mod_cast P.partSize_pos j
    have hle1 : 1 - 1 / (P.partSize j : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (P.partSize j : ℝ) := by positivity
      linarith
    have hnonneg : 0 ≤ 1 - 1 / (P.partSize j : ℝ) := by
      have : 1 / (P.partSize j : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
      linarith
    have : (1 - 1 / (P.partSize j : ℝ)) ^ t ≤ 1 := pow_le_one₀ hnonneg hle1
    linarith
  · have hn2 : (2 : ℝ) ≤ P.partSize j := by exact_mod_cast hge2 j
    have hm_pos : (0 : ℝ) < (P.partSize j : ℝ) - 1 := by linarith
    have hn_pos : (0 : ℝ) < P.partSize j := by linarith
    have hstep : Real.exp (-(1 / ((P.partSize j : ℝ) - 1))) ≤ 1 - 1 / (P.partSize j : ℝ) := by
      have h1 : 1 + 1 / ((P.partSize j : ℝ) - 1) ≤ Real.exp (1 / ((P.partSize j : ℝ) - 1)) := by
        linarith [Real.add_one_le_exp (1 / ((P.partSize j : ℝ) - 1))]
      have hpos1 : 0 < 1 + 1 / ((P.partSize j : ℝ) - 1) := by positivity
      have hinv := (inv_le_inv₀ (Real.exp_pos _) hpos1).2 h1
      rw [← Real.exp_neg] at hinv
      have halg : (1 + 1 / ((P.partSize j : ℝ) - 1))⁻¹ = 1 - 1 / (P.partSize j : ℝ) := by
        field_simp
        ring
      rwa [halg] at hinv
    have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) hstep t
    rw [← Real.exp_nat_mul] at hpow
    have harg : (t : ℝ) * -(1 / ((P.partSize j : ℝ) - 1)) =
        -(t : ℝ) / ((P.partSize j : ℝ) - 1) := by ring
    rw [harg] at hpow
    linarith

/-- Shifted-partition Jensen upper bound on `exactOhbfFpp` when `n_j ≥ 2`. -/
theorem exactOhbfFpp_le_exp_mean_pred (t : ℕ) (P : OhbfParams) (hp : 0 < P.p) (ht : 0 < t)
    (hge2 : ∀ j : Fin P.p, 2 ≤ P.partSize j) :
    exactOhbfFpp t P ≤
      (1 - Real.exp (-(t : ℝ) / P.p * ∑ j : Fin P.p, (1 : ℝ) / ((P.partSize j : ℝ) - 1))) ^
        P.p := by
  refine (exactOhbfFpp_le_prod_one_sub_exp_pred t P hge2).trans ?_
  have hp_pos : (0 : ℝ) < P.p := Nat.cast_pos.mpr hp
  have hp_ne : (P.p : ℝ) ≠ 0 := hp_pos.ne'
  have hm_pos : ∀ j : Fin P.p, 0 < (P.partSize j : ℝ) - 1 := fun j => by
    have : (2 : ℝ) ≤ P.partSize j := by exact_mod_cast hge2 j
    linarith
  have hu_neg : ∀ j : Fin P.p, -(t : ℝ) / ((P.partSize j : ℝ) - 1) < 0 := fun j =>
    div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr ht)) (hm_pos j)
  have h1_pos : ∀ j : Fin P.p, 0 < 1 - Real.exp (-(t : ℝ) / ((P.partSize j : ℝ) - 1)) := fun j => by
    have : Real.exp (-(t : ℝ) / ((P.partSize j : ℝ) - 1)) < 1 := Real.exp_lt_one_iff.2 (hu_neg j)
    linarith
  have hjensen := concaveOn_log_one_sub_exp.le_map_sum
    (t := Finset.univ)
    (w := fun _ : Fin P.p => (1 : ℝ) / P.p)
    (p := fun j : Fin P.p => -(t : ℝ) / ((P.partSize j : ℝ) - 1))
    (fun _ _ => by positivity)
    (by simp [hp_ne])
    (fun j _ => hu_neg j)
  have hmean_eq :
      ∑ j : Fin P.p, ((1 : ℝ) / P.p) • (-(t : ℝ) / ((P.partSize j : ℝ) - 1)) =
        -(t : ℝ) / P.p * ∑ j : Fin P.p, (1 : ℝ) / ((P.partSize j : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_eq_mul]
    ring
  rw [hmean_eq] at hjensen
  have hsum_log :
      ∑ j : Fin P.p, ((1 : ℝ) / P.p) •
          Real.log (1 - Real.exp (-(t : ℝ) / ((P.partSize j : ℝ) - 1))) =
        (1 / (P.p : ℝ)) *
          Real.log (∏ j : Fin P.p, (1 - Real.exp (-(t : ℝ) / ((P.partSize j : ℝ) - 1)))) := by
    rw [Real.log_prod (fun j _ => (h1_pos j).ne'), Finset.mul_sum]
    rfl
  rw [hsum_log] at hjensen
  have hlog_le :
      Real.log (∏ j : Fin P.p, (1 - Real.exp (-(t : ℝ) / ((P.partSize j : ℝ) - 1)))) ≤
        (P.p : ℝ) *
          Real.log
            (1 - Real.exp (-(t : ℝ) / P.p *
              ∑ j : Fin P.p, (1 : ℝ) / ((P.partSize j : ℝ) - 1))) := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hp_pos.le
    simpa [mul_assoc, hp_ne] using hmul
  have hmean_neg :
      -(t : ℝ) / P.p * ∑ j : Fin P.p, (1 : ℝ) / ((P.partSize j : ℝ) - 1) < 0 := by
    have hsum_pos : 0 < ∑ j : Fin P.p, (1 : ℝ) / ((P.partSize j : ℝ) - 1) :=
      Finset.sum_pos (fun j _ => div_pos one_pos (hm_pos j)) ⟨⟨0, hp⟩, Finset.mem_univ _⟩
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr ht))
      hp_pos) hsum_pos
  have hrhs_pos :
      0 < 1 - Real.exp (-(t : ℝ) / P.p * ∑ j : Fin P.p, (1 : ℝ) / ((P.partSize j : ℝ) - 1)) := by
    have : Real.exp (-(t : ℝ) / P.p * ∑ j : Fin P.p, (1 : ℝ) / ((P.partSize j : ℝ) - 1)) < 1 :=
      Real.exp_lt_one_iff.2 hmean_neg
    linarith
  have hlhs_pos : 0 < ∏ j : Fin P.p, (1 - Real.exp (-(t : ℝ) / ((P.partSize j : ℝ) - 1))) :=
    Finset.prod_pos fun j _ => h1_pos j
  have hexp := Real.exp_le_exp.2 hlog_le
  rw [Real.exp_log hlhs_pos, Real.exp_nat_mul, Real.exp_log hrhs_pos] at hexp
  exact hexp

/-- Elementary Bernoulli upper bound: `exactOhbfFpp t P ≤ ∏_{j=1}^p (t / n_j)`. -/
theorem exactOhbfFpp_le_prod_div (t : ℕ) (P : OhbfParams) :
    exactOhbfFpp t P ≤ ∏ j : Fin P.p, ((t : ℝ) / P.partSize j) := by
  unfold exactOhbfFpp
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · have hge1 : (1 : ℝ) ≤ P.partSize j := by exact_mod_cast P.partSize_pos j
    have hnonneg : 0 ≤ 1 - 1 / (P.partSize j : ℝ) := by
      have : 1 / (P.partSize j : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
      linarith
    have hle1 : 1 - 1 / (P.partSize j : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (P.partSize j : ℝ) := by positivity
      linarith
    have : (1 - 1 / (P.partSize j : ℝ)) ^ t ≤ 1 := pow_le_one₀ hnonneg hle1
    linarith
  · have hge1 : (1 : ℝ) ≤ P.partSize j := by exact_mod_cast P.partSize_pos j
    have hinv_le : 1 / (P.partSize j : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
    have hbern := one_add_mul_le_pow (a := -(1 / (P.partSize j : ℝ))) (by linarith) t
    have : 1 - (t : ℝ) / P.partSize j ≤ (1 - 1 / (P.partSize j : ℝ)) ^ t := by
      have h1 : (1 : ℝ) + -(1 / (P.partSize j : ℝ)) = 1 - 1 / (P.partSize j : ℝ) := by ring
      have h2 : (1 : ℝ) + (t : ℝ) * -(1 / (P.partSize j : ℝ)) =
          1 - (t : ℝ) / (P.partSize j : ℝ) := by ring
      linarith [h1 ▸ h2 ▸ hbern]
    linarith

/-- Nonnegativity of `exactOhbfFpp`. -/
theorem exactOhbfFpp_nonneg (t : ℕ) (P : OhbfParams) : 0 ≤ exactOhbfFpp t P := by
  unfold exactOhbfFpp
  refine Finset.prod_nonneg fun j _ => ?_
  have hge1 : (1 : ℝ) ≤ P.partSize j := by exact_mod_cast P.partSize_pos j
  have hnonneg : 0 ≤ 1 - 1 / (P.partSize j : ℝ) := by
    have : 1 / (P.partSize j : ℝ) ≤ 1 := div_le_one_of_le₀ hge1 (by positivity)
    linarith
  have hle1 : 1 - 1 / (P.partSize j : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / (P.partSize j : ℝ) := by positivity
    linarith
  have : (1 - 1 / (P.partSize j : ℝ)) ^ t ≤ 1 := pow_le_one₀ hnonneg hle1
  linarith

/-- Equation (1) is an exponential approximation rather than an exact identity: for `p = 1`,
`n_0 = 2`, and `t = 2`, `exactOhbfFpp = 3/4 > 1 - e^{-1} = eq1OhbfFpp`. -/
theorem eq1OhbfFpp_lt_exactOhbfFpp_example :
    ∃ P : OhbfParams, eq1OhbfFpp 2 P < exactOhbfFpp 2 P := by
  let P : OhbfParams :=
    { p := 1
      partSize := ![2]
      partSize_pos := fun j => by fin_cases j; norm_num
      coprime := fun i j hij => by fin_cases i; fin_cases j; exact (hij rfl).elim }
  refine ⟨P, ?_⟩
  have h1 : eq1OhbfFpp 2 P = 1 - Real.exp (-1) := by
    rw [eq1OhbfFpp_eq_exp_mean 2 P (by decide : 0 < P.p)]
    simp [P]
  have h2 : exactOhbfFpp 2 P = 3 / 4 := by
    simp only [exactOhbfFpp, P, Fin.prod_univ_one, Matrix.cons_val_zero]
    norm_num
  rw [h1, h2]
  have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hinv : (1 : ℝ) / 4 < Real.exp (-1) := by
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).2 he
  linarith

/-! ### Concrete 32-bit Parameter Verification (Section IV.B, `main.tex:443-447`) -/

/-- The 8 partition sizes `[971, 977, 983, 991, 997, 1009, 1013, 1019]` selected in Section IV.B
(`main.tex:446`) for 32-bit security with `t = 64, k = 16, p = 8`. -/
def sec32Partitions : Fin 8 → ℕ :=
  ![971, 977, 983, 991, 997, 1009, 1013, 1019]

/-- Every partition size in `sec32Partitions` is prime. -/
theorem sec32Partitions_prime (j : Fin 8) : Nat.Prime (sec32Partitions j) := by
  fin_cases j <;> simp only [sec32Partitions] <;> norm_num

/-- `sec32Partitions` is injective (all 8 primes are distinct). -/
theorem sec32Partitions_injective : Function.Injective sec32Partitions := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [sec32Partitions] at hij ⊢

/-- Valid `OhbfParams` for the Section IV.B 32-bit parameter selection (`main.tex:443-447`). -/
def sec32OhbfParams : OhbfParams where
  p := 8
  partSize := sec32Partitions
  partSize_pos := fun j => (sec32Partitions_prime j).pos
  coprime := fun i j hij =>
    (Nat.coprime_primes (sec32Partitions_prime i) (sec32Partitions_prime j)).2
      (fun heq => hij (sec32Partitions_injective heq))

/-- Total size of the Section IV.B 32-bit `OHBF` is `7960` bits = `995` bytes (`main.tex:443`). -/
theorem sec32_total_bits : ohbfTotalBits sec32OhbfParams = 7960 ∧ 7960 = 995 * 8 := by
  constructor
  · rw [ohbfTotalBits_eq]
    change ∑ j : Fin 8, sec32Partitions j = 7960
    decide
  · norm_num

/-- Parameter checks from Section IV.B (`main.tex:443`): `k log₂ t = 96` and
`k (log₂ t - log₂ k) = 32` for `t = 64, k = 16`. -/
theorem sec32_hors_security :
    16 * Nat.log 2 64 = 96 ∧ 16 * (Nat.log 2 64 - Nat.log 2 16) = 32 := by
  decide

private theorem one_sub_exp_neg_lt_inv_sixteen {x : ℝ} (hx1 : x ≤ 6441 / 100000) :
    1 - Real.exp (-x) < (1 : ℝ) / 16 := by
  have hbase : 1 - x / 32 ≤ Real.exp (-(x / 32)) := by
    have := Real.add_one_le_exp (-(x / 32))
    linarith
  have hnonneg : 0 ≤ 1 - x / 32 := by linarith
  have hpow : (1 - x / 32) ^ 32 ≤ Real.exp (-x) := by
    have hp := pow_le_pow_left₀ hnonneg hbase 32
    rw [← Real.exp_nat_mul] at hp
    have harg : ((32 : ℕ) : ℝ) * -(x / 32) = -x := by push_cast; ring
    rwa [harg] at hp
  have hnum : (15 : ℝ) / 16 < (1 - (6441 : ℝ) / 100000 / 32) ^ 32 := by norm_num
  have hmono : (1 - (6441 : ℝ) / 100000 / 32) ^ 32 ≤ (1 - x / 32) ^ 32 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 32
  linarith

/-- Verification of Section IV.B (`main.tex:443-447`): Equation (1) gives `fpp < 2^{-32}` for
`t = 64` and `Partitions = [971, 977, 983, 991, 997, 1009, 1013, 1019]`. -/
theorem sec32_eq1OhbfFpp_lt : eq1OhbfFpp 64 sec32OhbfParams < (1 : ℝ) / ((2 ^ 32 : ℕ) : ℝ) := by
  rw [eq1OhbfFpp_eq_exp_mean 64 sec32OhbfParams (by decide : 0 < sec32OhbfParams.p)]
  set x : ℝ := (64 : ℝ) / 8 * ∑ j : Fin 8, (1 : ℝ) / sec32Partitions j
  have hx_eq : -((64 : ℕ) : ℝ) / (sec32OhbfParams.p : ℝ) *
      ∑ j : Fin sec32OhbfParams.p, (1 : ℝ) / sec32OhbfParams.partSize j = -x := by
    change -((64 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) * ∑ j : Fin 8, (1 : ℝ) / sec32Partitions j = -x
    simp only [x]
    push_cast
    ring
  rw [hx_eq]
  have hx0 : 0 ≤ x := by
    simp only [x]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => by positivity)
  have hx1 : x ≤ 6441 / 100000 := by
    simp only [x, Fin.sum_univ_eight, sec32Partitions, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hbase : 1 - Real.exp (-x) < (1 : ℝ) / 16 := one_sub_exp_neg_lt_inv_sixteen hx1
  have hbase_nn : 0 ≤ 1 - Real.exp (-x) := by
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hx0)
    linarith
  calc
    (1 - Real.exp (-x)) ^ sec32OhbfParams.p
        = (1 - Real.exp (-x)) ^ 8 := rfl
    _ < ((1 : ℝ) / 16) ^ 8 := pow_lt_pow_left₀ hbase hbase_nn (by norm_num)
    _ = (1 : ℝ) / ((2 ^ 32 : ℕ) : ℝ) := by norm_num

/-- Stronger exact verification of Section IV.B (`main.tex:443-447`): for every `t ≤ 64`
(in particular `t = 64`), the exact uniform-hash `OHBF` false positive probability
`exactOhbfFpp t sec32OhbfParams` is strictly below `2^{-32}`. -/
theorem sec32_exactOhbfFpp_lt (t : ℕ) (ht : t ≤ 64) :
    exactOhbfFpp t sec32OhbfParams < (1 : ℝ) / ((2 ^ 32 : ℕ) : ℝ) := by
  refine (exactOhbfFpp_mono ht sec32OhbfParams).trans_lt ?_
  have hge2 : ∀ j : Fin sec32OhbfParams.p, 2 ≤ sec32OhbfParams.partSize j := fun j =>
    (sec32Partitions_prime j).two_le
  have hbound := exactOhbfFpp_le_exp_mean_pred 64 sec32OhbfParams (by decide) (by decide) hge2
  set x : ℝ := (64 : ℝ) / 8 * ∑ j : Fin 8, (1 : ℝ) / ((sec32Partitions j : ℝ) - 1)
  have hx_eq : -((64 : ℕ) : ℝ) / (sec32OhbfParams.p : ℝ) *
      ∑ j : Fin sec32OhbfParams.p, (1 : ℝ) / ((sec32OhbfParams.partSize j : ℝ) - 1) = -x := by
    change -((64 : ℕ) : ℝ) / ((8 : ℕ) : ℝ) *
      ∑ j : Fin 8, (1 : ℝ) / ((sec32Partitions j : ℝ) - 1) = -x
    simp only [x]
    push_cast
    ring
  rw [hx_eq] at hbound
  have hx0 : 0 ≤ x := by
    simp only [x]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ?_)
    have h2 : (2 : ℝ) ≤ sec32Partitions j := by exact_mod_cast (sec32Partitions_prime j).two_le
    exact div_nonneg zero_le_one (by linarith)
  have hx1 : x ≤ 6441 / 100000 := by
    simp only [x, Fin.sum_univ_eight, sec32Partitions, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    norm_num
  have hbase : 1 - Real.exp (-x) < (1 : ℝ) / 16 := one_sub_exp_neg_lt_inv_sixteen hx1
  have hbase_nn : 0 ≤ 1 - Real.exp (-x) := by
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hx0)
    linarith
  calc
    exactOhbfFpp 64 sec32OhbfParams
        ≤ (1 - Real.exp (-x)) ^ 8 := hbound
    _ < ((1 : ℝ) / 16) ^ 8 := pow_lt_pow_left₀ hbase hbase_nn (by norm_num)
    _ = (1 : ℝ) / ((2 ^ 32 : ℕ) : ℝ) := by norm_num

/-! ### Exact weak-message distinct-index probability (Table II(a) note, `main.tex:587`) -/

/-- Uniform trial experiment testing whether `k` independent uniform draws in `Fin t` are
pairwise distinct (weak-message mitigation, `main.tex:383, 587`). -/
noncomputable def distinctIndicesGame (t k : ℕ) (ht : 0 < t) : Game :=
  let _ : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  (PMF.uniformOfFintype (Fin k → Fin t)).map (fun f => decide (Function.Injective f))

/-- Exact probability that `k` independent uniform draws in `Fin t` are pairwise distinct:
`t.descFactorial k / t^k = (t(t-1)...(t-k+1)) / t^k` (so the expected geometric trial count `μ`
is `t^k / t.descFactorial k`, clarifying the off-by-one `t-k` in `main.tex:587`). -/
theorem coe_succProbability_distinctIndices (t k : ℕ) (ht : 0 < t) :
    ((distinctIndicesGame t k ht).succProbability : ℝ) =
      (Nat.descFactorial t k : ℝ) / (t : ℝ) ^ k := by
  let _ : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  rw [distinctIndicesGame, coe_succProbability_map_uniformOfFintype]
  have heq : {f : Fin k → Fin t // decide (Function.Injective f) = true} ≃ (Fin k ↪ Fin t) :=
    { toFun := fun ⟨f, hf⟩ => ⟨f, decide_eq_true_iff.1 hf⟩
      invFun := fun f => ⟨f, decide_eq_true_iff.2 f.injective⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_embedding_eq, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  push_cast
  rfl

end Papers.arxiv_2409_10813
