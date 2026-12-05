module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.Defs
public import Papers.arxiv_2410_21942.Additive
public import Papers.arxiv_2410_21942.LargeItems
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Color Coding for Small Items (`lem:small-items-high-dim`, `lem:small-items`)

Formalizes Section 4.2 (`sec:high-dim:sec:color-coding`, `main.tex:575-608`) and Lemma 3.2
(`lem:small-items`, `main.tex:406-411`):
- **Hoeffding's Inequality** (`hoeffding_inequality`, `main.tex:587-592`), derived directly from
  Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` and
  `ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`.
- **Uniform random partitioning** (`partitionPart`) and its deterministic multiset-splitting and
  one-sided subset-sum inclusion invariants.
- **Lemma 4.3 (`lem:small-items-high-dim`, `smallItems_highDim_prob`, `main.tex:578-608`)**: for
  $K \ge 1$ and $X \subseteq [0 \dots t / K^5]^d$, a uniformly random partition
  $X = X_1 \sqcup \dots \sqcup X_K$ satisfies
  $\mathcal{S}(X, t) = \bigl(\sum_{k=1}^K \mathcal{S}(X_k, \lfloor(1 + 1/K)(t/K)\rfloor)\bigr)
  \cap [0 \dots t]^d$ with probability at least $1 - \exp(-K) \cdot |\mathcal{S}(X, t)| \cdot d$.
- **Existential corollary** (`exists_smallItems_partition`) used in Section 5 (`Unbounded.lean`),
  and **Lemma 3.2 (`lem:small-items`, `smallItems_1d_prob`, `main.tex:406-411`)** in 1D.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise
open MeasureTheory ProbabilityTheory

/-! ### Hoeffding's Inequality (`main.tex:587-592`) -/

/-- **Hoeffding's Inequality (`main.tex:587-592`)**: for independent real random variables
`Z_i ∈ [a_i, b_i]` (`i ∈ s`) on a probability space `(Ω, μ)` and `lam ≥ 0`,
`Pr[∑ Z_i - ∑ E[Z_i] ≥ lam] ≤ exp(-2 lam^2 / ∑ (b_i - a_i)^2)`. -/
theorem hoeffding_inequality {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Finset ι} {Z : ι → Ω → ℝ} {a b : ι → ℝ} {lam : ℝ}
    (h_indep : iIndepFun Z μ)
    (h_meas : ∀ i ∈ s, Measurable (Z i))
    (h_bdd : ∀ i ∈ s, ∀ ω, Z i ω ∈ Set.Icc (a i) (b i))
    (hlam : 0 ≤ lam) :
    μ.real {ω | lam ≤ (∑ i ∈ s, Z i ω) - ∑ i ∈ s, ∫ ω', Z i ω' ∂μ} ≤
      Real.exp (-(2 * lam ^ 2) / ∑ i ∈ s, (b i - a i) ^ 2) := by
  let Y : ι → Ω → ℝ := fun i ω ↦ Z i ω - ∫ ω', Z i ω' ∂μ
  let c : ι → NNReal := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  have hY_indep : iIndepFun Y μ :=
    h_indep.comp (fun i x ↦ x - ∫ ω', Z i ω' ∂μ) (fun _ ↦ measurable_id.sub measurable_const)
  have hY_subG : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) μ := fun i hi ↦
    hasSubgaussianMGF_of_mem_Icc (h_meas i hi).aemeasurable
      (Filter.Eventually.of_forall (h_bdd i hi))
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG hlam
  have hevent : {ω | lam ≤ (∑ i ∈ s, Z i ω) - ∑ i ∈ s, ∫ ω', Z i ω' ∂μ} =
      {ω | lam ≤ ∑ i ∈ s, Y i ω} := by
    ext ω
    simp [Y, Finset.sum_sub_distrib]
  rw [hevent]
  refine htail.trans_eq (congrArg Real.exp ?_)
  have hden : (2 : ℝ) * (∑ i ∈ s, (c i : ℝ)) = (∑ i ∈ s, (b i - a i) ^ 2) / 2 := by
    have hterm : ∀ i, (c i : ℝ) = (b i - a i) ^ 2 / 4 := fun i ↦ by
      simp only [c, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
        NNReal.coe_ofNat, div_pow, sq_abs]
      norm_num
    simp_rw [hterm, ← Finset.sum_div]
    ring
  rw [NNReal.coe_sum, hden, div_div_eq_mul_div]
  ring

/-! ### Uniform random partition helpers -/

/-- The `k`-th part of a partition of list `X` induced by coloring `f : Fin X.length → Fin K`. -/
def partitionPart {α : Type*} {K : ℕ} (X : List α) (f : Fin X.length → Fin K) (k : Fin K) :
    List α :=
  (List.finRange X.length).filterMap fun j ↦
    if f j = k then some (X[j.val]'j.isLt) else none

private theorem sum_filterMap_eq_map {α : Type*} {n K : ℕ} (X : List α) (hn : X.length = n)
    (f : Fin n → Fin K) (l : List (Fin n)) :
    (∑ k : Fin K, ((l.filterMap fun j ↦
      if f j = k then some (X[j.val]'(hn.symm ▸ j.isLt)) else none) : Multiset α)) =
      (l.map fun j ↦ X[j.val]'(hn.symm ▸ j.isLt) : Multiset α) := by
  induction l with
  | nil => simp
  | cons j js ih =>
    simp only [List.filterMap_cons, List.map_cons]
    have hrew : (∑ k : Fin K, (((match (if f j = k then some (X[j.val]'(hn.symm ▸ j.isLt))
          else none) with
        | none => js.filterMap fun j' ↦
            if f j' = k then some (X[j'.val]'(hn.symm ▸ j'.isLt)) else none
        | some a => a :: js.filterMap fun j' ↦
            if f j' = k then some (X[j'.val]'(hn.symm ▸ j'.isLt)) else none) : List α) :
          Multiset α)) =
        ∑ k : Fin K,
          ((if k = f j then ({X[j.val]'(hn.symm ▸ j.isLt)} : Multiset α) else 0) +
            ((js.filterMap fun j' ↦
              if f j' = k then some (X[j'.val]'(hn.symm ▸ j'.isLt)) else none) : Multiset α)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hfk : f j = k
      · subst hfk
        simp only [↓reduceIte]
        rfl
      · have hkf : k ≠ f j := Ne.symm hfk
        simp only [hfk, hkf, ↓reduceIte, zero_add]
    refine hrew.trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, ih]
    rfl

/-- The multiset sum of all parts `partitionPart X f k` equals `X`. -/
theorem sum_multiset_partitionPart {α : Type*} {K : ℕ} (X : List α)
    (f : Fin X.length → Fin K) :
    (∑ k : Fin K, (partitionPart X f k : Multiset α)) = (X : Multiset α) := by
  have h := sum_filterMap_eq_map X rfl f (List.finRange X.length)
  have hmap : (List.finRange X.length).map (fun j ↦ X[j.val]'j.isLt) = X := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
  simpa [partitionPart, hmap] using h

/-- The lengths of all parts `partitionPart X f k` sum to `X.length`. -/
theorem sum_length_partitionPart {α : Type*} {K : ℕ} (X : List α)
    (f : Fin X.length → Fin K) :
    ∑ k : Fin K, (partitionPart X f k).length = X.length := by
  have h := congrArg Multiset.card (sum_multiset_partitionPart X f)
  simpa [map_sum] using h

/-- The length of part `k` equals the number of indices mapped to `k` by `f`. -/
theorem length_partitionPart {α : Type*} {K : ℕ} (X : List α)
    (f : Fin X.length → Fin K) (k : Fin K) :
    (partitionPart X f k).length =
      (Finset.univ.filter fun j : Fin X.length ↦ f j = k).card := by
  unfold partitionPart
  have h1 : ((List.finRange X.length).filterMap fun j ↦
      if f j = k then some (X[j.val]'j.isLt) else none).length =
      ((List.finRange X.length).filter fun j ↦ decide (f j = k)).length := by
    generalize List.finRange X.length = l
    induction l with
    | nil => rfl
    | cons j js ihs =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases hfk : f j = k <;> simp [hfk, ihs]
  rw [h1]
  have h2 : (((List.finRange X.length).filter fun j ↦ decide (f j = k)) :
      Multiset (Fin X.length)) =
      (Finset.univ.filter fun j : Fin X.length ↦ f j = k).val := rfl
  rw [← Multiset.coe_card, h2]
  rfl

/-- Every element of `partitionPart X f k` is an element of `X`. -/
theorem mem_of_mem_partitionPart {α : Type*} {K : ℕ} {X : List α}
    {f : Fin X.length → Fin K} {k : Fin K} {x : α} (hx : x ∈ partitionPart X f k) :
    x ∈ X := by
  unfold partitionPart at hx
  rw [List.mem_filterMap] at hx
  obtain ⟨j, _, hj⟩ := hx
  split_ifs at hj
  have hEq : X[j.val]'j.isLt = x := Option.some.inj hj
  rw [← hEq]
  exact List.getElem_mem j.isLt

/-- Every partial sum over indices hashed to `k` lies in `subsetSums (partitionPart X f k)`. -/
theorem mem_partitionPart_subsetSums {α : Type*} [AddCommMonoid α] [DecidableEq α] {K : ℕ}
    (X : List α) (f : Fin X.length → Fin K) (k : Fin K) (I : Finset (Fin X.length)) :
    (∑ j ∈ I.filter (fun j ↦ f j = k), X[j.val]'j.isLt) ∈
      subsetSums (partitionPart X f k : Multiset α) := by
  refine mem_subsetSums_iff.2 ⟨(I.filter (fun j ↦ f j = k)).val.map fun j ↦ X[j.val]'j.isLt,
    ?_, rfl⟩
  have hle_univ : (I.filter (fun j ↦ f j = k)).val ≤
      (Finset.univ.filter (fun j : Fin X.length ↦ f j = k)).val :=
    Finset.val_le_iff.2 (Finset.filter_subset_filter _ (Finset.subset_univ I))
  have hpart_eq : (partitionPart X f k : Multiset α) =
      ((Finset.univ.filter (fun j : Fin X.length ↦ f j = k)).val).map fun j ↦ X[j.val]'j.isLt := by
    have hfilt : partitionPart X f k =
        ((List.finRange X.length).filter (fun j ↦ decide (f j = k))).map
          fun j ↦ X[j.val]'j.isLt := by
      unfold partitionPart
      generalize List.finRange X.length = l
      induction l with
      | nil => rfl
      | cons j js ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        by_cases hfk : f j = k
        · simp [hfk, ih]
        · simp [hfk, ih]
    rw [hfilt]
    have hmap_coe : ((((List.finRange X.length).filter (fun j ↦ decide (f j = k))).map
        fun j : Fin X.length ↦ X[j.val]'j.isLt : List α) : Multiset α) =
        ((((List.finRange X.length).filter (fun j ↦ decide (f j =
          k))) : Multiset (Fin X.length)).map
          fun j : Fin X.length ↦ X[j.val]'j.isLt) := rfl
    rw [hmap_coe]
    congr 1
  rw [hpart_eq]
  exact Multiset.map_le_map hle_univ

/-- Pointwise membership in a finite sum of finsets. -/
theorem sum_mem_finset_sum {ι α : Type*} [AddCommMonoid α] [DecidableEq α]
    {s : Finset ι} {f : ι → α} {F : ι → Finset α} (h : ∀ i ∈ s, f i ∈ F i) :
    ∑ i ∈ s, f i ∈ ∑ i ∈ s, F i := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Finset.mem_singleton_self 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Finset.add_mem_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Pointwise monotonicity of finite sums of finsets. -/
theorem sum_finset_subset_sum {ι α : Type*} [AddCommMonoid α] [DecidableEq α]
    {s : Finset ι} {f g : ι → Finset α} (h : ∀ i ∈ s, f i ⊆ g i) :
    ∑ i ∈ s, f i ⊆ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Finset.add_subset_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Deterministic one-sided inclusion for any partition `f` and sub-target `u`:
`(∑ k, S(X_k, u)) ∩ [0 .. t]^d ⊆ S(X, t)`. -/
theorem sum_subsetSumsUpTo_partitionPart_subset {d K : ℕ} (X : List (Fin d → ℕ))
    (f : Fin X.length → Fin K) (u t : ℕ) :
    (∑ k : Fin K, subsetSumsUpTo d (partitionPart X f k : Multiset (Fin d → ℕ)) u) ∩ box d t ⊆
      subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t := by
  intro z hz
  obtain ⟨hsum, hbox⟩ := Finset.mem_inter.1 hz
  refine mem_subsetSumsUpTo_iff.2 ⟨?_, mem_box_iff.1 hbox⟩
  have hsub : ∑ k : Fin K, subsetSumsUpTo d (partitionPart X f k : Multiset (Fin d → ℕ)) u ⊆
      ∑ k : Fin K, subsetSums (partitionPart X f k : Multiset (Fin d → ℕ)) :=
    sum_finset_subset_sum fun k _ z' hz' ↦ (mem_subsetSumsUpTo_iff.1 hz').1
  have hsum_eq : ∑ k : Fin K, subsetSums (partitionPart X f k : Multiset (Fin d → ℕ)) =
      subsetSums (∑ k : Fin K, (partitionPart X f k : Multiset (Fin d → ℕ))) := by
    have haux : ∀ s : Finset (Fin K),
        ∑ k ∈ s, subsetSums (partitionPart X f k : Multiset (Fin d → ℕ)) =
          subsetSums (∑ k ∈ s, (partitionPart X f k : Multiset (Fin d → ℕ))) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        ext y
        simp only [Finset.sum_empty, subsetSums_zero]
        rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, subsetSums_add]
    exact haux Finset.univ
  have hz' := hsub hsum
  rw [hsum_eq, sum_multiset_partitionPart X f] at hz'
  exact hz'

/-! ### Uniform product equivalence -/

/-- The independent `n`-fold product of `uniformOfFintype (Fin K)` equals
`uniformOfFintype (Fin n → Fin K)`. -/
theorem pi_uniformOfFintype_eq (n K : ℕ) [Nonempty (Fin K)] :
    Cslib.Probability.PMF.pi (fun _ : Fin n ↦ Cslib.Probability.PMF.uniformOfFintype (Fin K)) =
      Cslib.Probability.PMF.uniformOfFintype (Fin n → Fin K) := by
  ext f
  simp only [Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
    Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [← ENNReal.inv_pow, Nat.cast_pow]

/-! ### Lemma 4.3 (`lem:small-items-high-dim`) and Lemma 3.2 (`lem:small-items`) -/

private theorem smallItems_single_coord_tail {d K : ℕ} (hK : 1 ≤ K)
    (X : List (Fin d → ℕ)) (t : ℕ)
    (hX : ∀ x ∈ X, x ∈ box d (t / K ^ 5))
    {I : Finset (Fin X.length)}
    (hIbox : ∑ j ∈ I, X[j.val]'j.isLt ∈ box d t)
    (k : Fin K) (ℓ : Fin d) :
    let _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 hK
    let p_unif := Cslib.Probability.PMF.uniformOfFintype (Fin X.length → Fin K)
    (p_unif.toOuterMeasure {f : Fin X.length → Fin K |
      smallTarget K t < ∑ j ∈ I.filter (fun j ↦ f j = k), (X[j.val]'j.isLt) ℓ}).toReal ≤
      Real.exp (-(2 * (K : ℝ))) := by
  dsimp only
  let : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 hK
  let : MeasurableSpace (Fin K) := ⊤
  have : MeasurableSingletonClass (Fin K) := ⟨fun _ ↦ trivial⟩
  set p_pi := Cslib.Probability.PMF.pi
    (fun _ : Fin X.length ↦ Cslib.Probability.PMF.uniformOfFintype (Fin K))
  have hpi_eq : p_pi = Cslib.Probability.PMF.uniformOfFintype (Fin X.length → Fin K) :=
    pi_uniformOfFintype_eq X.length K
  rw [← hpi_eq]
  set μ := p_pi.toMeasure
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  let Z : Fin X.length → (Fin X.length → Fin K) → ℝ := fun j f ↦
    if f j = k then ((X[j.val]'j.isLt) ℓ : ℝ) else 0
  let a : Fin X.length → ℝ := fun _ ↦ 0
  let b : Fin X.length → ℝ := fun j ↦ ((X[j.val]'j.isLt) ℓ : ℝ)
  have hZ_indep : iIndepFun Z μ := by
    have hcoord := Cslib.Probability.PMF.iIndepFun_pi
      (fun _ : Fin X.length ↦ Cslib.Probability.PMF.uniformOfFintype (Fin K))
    exact hcoord.comp (fun j c ↦ if c = k then ((X[j.val]'j.isLt) ℓ : ℝ) else 0)
      (fun _ ↦ measurable_from_top)
  have hZ_meas : ∀ j ∈ I, Measurable (Z j) := fun j _ ↦
    (measurable_from_top : Measurable (fun c : Fin K ↦
      if c = k then ((X[j.val]'j.isLt) ℓ : ℝ) else 0)).comp (measurable_pi_apply j)
  have hZ_bdd : ∀ j ∈ I, ∀ f, Z j f ∈ Set.Icc (a j) (b j) := fun j _ f ↦ by
    dsimp only [Z, a, b]
    split_ifs
    · exact ⟨Nat.cast_nonneg _, le_rfl⟩
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  have hEZ : ∀ j : Fin X.length, ∫ f, Z j f ∂μ = ((X[j.val]'j.isLt) ℓ : ℝ) / (K : ℝ) := by
    intro j
    rw [PMF.integral_eq_sum]
    simp only [smul_eq_mul, Z]
    rw [Cslib.Probability.PMF.sum_pi_mul_eval
      (fun _ : Fin X.length ↦ Cslib.Probability.PMF.uniformOfFintype (Fin K)) j
      (fun c ↦ if c = k then ((X[j.val]'j.isLt) ℓ : ℝ) else 0)]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, inv_mul_eq_div]
  have hsum_x_le : ∑ j ∈ I, ((X[j.val]'j.isLt) ℓ : ℝ) ≤ (t : ℝ) := by
    have h := mem_box_iff.1 hIbox ℓ
    simp only [Finset.sum_apply] at h
    exact_mod_cast h
  have hsum_EZ_le : ∑ j ∈ I, ∫ f, Z j f ∂μ ≤ (t : ℝ) / (K : ℝ) := by
    simp_rw [hEZ, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right hsum_x_le hKpos.le
  have hsum_sq_le : ∑ j ∈ I, (b j - a j) ^ 2 ≤ (t : ℝ) ^ 2 / (K : ℝ) ^ 5 := by
    have hitem_le : ∀ j ∈ I, ((X[j.val]'j.isLt) ℓ : ℝ) ≤ (t : ℝ) / (K : ℝ) ^ 5 := by
      intro j _
      have hmem := mem_box_iff.1 (hX (X[j.val]'j.isLt) (List.getElem_mem j.isLt)) ℓ
      have h1 : ((X[j.val]'j.isLt) ℓ : ℝ) ≤ ((t / K ^ 5 : ℕ) : ℝ) := Nat.cast_le.2 hmem
      have h2 : ((t / K ^ 5 : ℕ) : ℝ) ≤ (t : ℝ) / (K : ℝ) ^ 5 := by
        rw [le_div_iff₀ (pow_pos hKpos 5)]
        exact_mod_cast Nat.div_mul_le_self t (K ^ 5)
      exact h1.trans h2
    calc
      ∑ j ∈ I, (b j - a j) ^ 2
        = ∑ j ∈ I, ((X[j.val]'j.isLt) ℓ : ℝ) * ((X[j.val]'j.isLt) ℓ : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [a, b]; ring
      _ ≤ ∑ j ∈ I, ((t : ℝ) / (K : ℝ) ^ 5) * ((X[j.val]'j.isLt) ℓ : ℝ) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hitem_le j hj)
            (Nat.cast_nonneg _)
      _ = ((t : ℝ) / (K : ℝ) ^ 5) * ∑ j ∈ I, ((X[j.val]'j.isLt) ℓ : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ ((t : ℝ) / (K : ℝ) ^ 5) * (t : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_x_le (by positivity)
      _ = (t : ℝ) ^ 2 / (K : ℝ) ^ 5 := by ring
  by_cases hzero : ∑ j ∈ I, (b j - a j) ^ 2 = 0
  · have hall0 : ∀ j ∈ I, (X[j.val]'j.isLt) ℓ = 0 := by
      intro j hj
      have hsq : (b j - a j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).1 hzero j hj
      have h0 : ((X[j.val]'j.isLt) ℓ : ℝ) = 0 := by
        dsimp only [a, b] at hsq; nlinarith
      exact Nat.cast_eq_zero.1 h0
    have hemp : {f : Fin X.length → Fin K |
        smallTarget K t < ∑ j ∈ I.filter (fun j ↦ f j = k), (X[j.val]'j.isLt) ℓ} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hsum0 : ∑ j ∈ I.filter (fun j ↦ f j = k), (X[j.val]'j.isLt) ℓ = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hall0 j (Finset.mem_filter.1 hj).1
      rw [hsum0]; exact Nat.zero_le _
    rw [hemp]
    simp only [PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, ENNReal.toReal_zero]
    positivity
  · have hden_pos : 0 < ∑ j ∈ I, (b j - a j) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hzero)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by
      by_contra ht0
      have hteq : (t : ℝ) = 0 := le_antisymm (not_lt.1 ht0) (Nat.cast_nonneg t)
      rw [hteq] at hsum_sq_le
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hsum_sq_le
      linarith
    set lam : ℝ := (t : ℝ) / ((K : ℝ) ^ 2)
    have hsub_ev : {f : Fin X.length → Fin K |
        smallTarget K t < ∑ j ∈ I.filter (fun j ↦ f j = k), (X[j.val]'j.isLt) ℓ} ⊆
        {f : Fin X.length → Fin K | lam ≤ (∑ j ∈ I, Z j f) - ∑ j ∈ I, ∫ f', Z j f' ∂μ} := by
      intro f hf
      simp only [Set.mem_ofPred_eq] at hf ⊢
      have hZsum : ∑ j ∈ I, Z j f =
          ((∑ j ∈ I.filter (fun j ↦ f j = k), (X[j.val]'j.isLt) ℓ : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.sum_filter]
      rw [hZsum]
      have hgt : ((K : ℝ) + 1) * (t : ℝ) / ((K : ℝ) * (K : ℝ)) <
          ((∑ j ∈ I.filter (fun j ↦ f j = k), (X[j.val]'j.isLt) ℓ : ℕ) : ℝ) :=
        div_lt_of_smallTarget_lt hK hf
      have hsplit : ((K : ℝ) + 1) * (t : ℝ) / ((K : ℝ) * (K : ℝ)) =
          (t : ℝ) / (K : ℝ) + lam := by
        dsimp only [lam]; field_simp [hKpos.ne']
      linarith
    have hmeas_to_outer : (p_pi.toOuterMeasure {f : Fin X.length → Fin K |
        smallTarget K t < ∑ j ∈ I.filter (fun j ↦ f j = k), (X[j.val]'j.isLt) ℓ}).toReal ≤
        μ.real {f : Fin X.length → Fin K | lam ≤ (∑ j ∈ I, Z j f) - ∑ j ∈ I, ∫ f', Z j f' ∂μ} := by
      have h1 : p_pi.toOuterMeasure {f : Fin X.length → Fin K |
          smallTarget K t < ∑ j ∈ I.filter (fun j ↦ f j = k), (X[j.val]'j.isLt) ℓ} ≤
          μ {f : Fin X.length → Fin K | lam ≤ (∑ j ∈ I, Z j f) - ∑ j ∈ I, ∫ f', Z j f' ∂μ} := by
        rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet]
        exact p_pi.toOuterMeasure.mono hsub_ev
      exact ENNReal.toReal_mono (measure_ne_top μ _) h1
    have hhoef := hoeffding_inequality (lam := lam) hZ_indep hZ_meas hZ_bdd (by positivity)
    have hexp_le : Real.exp (-(2 * lam ^ 2) / ∑ j ∈ I, (b j - a j) ^ 2) ≤
        Real.exp (-(2 * (K : ℝ))) := by
      refine Real.exp_le_exp.2 ?_
      have hfrac : 2 * (K : ℝ) ≤ (2 * lam ^ 2) / ∑ j ∈ I, (b j - a j) ^ 2 := by
        rw [le_div_iff₀ hden_pos]
        have hmul := mul_le_mul_of_nonneg_left hsum_sq_le (by positivity : (0 : ℝ) ≤ 2 * (K : ℝ))
        have hEq : 2 * (K : ℝ) * ((t : ℝ) ^ 2 / (K : ℝ) ^ 5) = 2 * lam ^ 2 := by
          dsimp only [lam]; field_simp [hKpos.ne']
        linarith
      linarith [show -(2 * lam ^ 2) / ∑ j ∈ I, (b j - a j) ^ 2 =
        -((2 * lam ^ 2) / ∑ j ∈ I, (b j - a j) ^ 2) by ring]
    exact hmeas_to_outer.trans (hhoef.trans hexp_le)

/-- **Lemma 4.3 (`lem:small-items-high-dim`, `main.tex:578-608`)**:
For `K ≥ 1` and `X ⊆ [0 .. t / K^5]^d`, a uniformly random partition `f : Fin X.length → Fin K`
satisfies `S(X, t) = (∑ k, S(X_k, smallTarget K t)) ∩ [0 .. t]^d` with probability at least
`1 - exp(-K) * |S(X, t)| * d`. -/
theorem smallItems_highDim_prob {d K : ℕ} (hK : 1 ≤ K)
    (X : List (Fin d → ℕ)) (t : ℕ)
    (hX : ∀ x ∈ X, x ∈ box d (t / K ^ 5)) :
    let _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 hK
    let good : Set (Fin X.length → Fin K) := {f |
      subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t =
        (∑ k : Fin K, subsetSumsUpTo d
          (partitionPart X f k : Multiset (Fin d → ℕ)) (smallTarget K t)) ∩ box d t}
    1 - Real.exp (-(K : ℝ)) *
      ((subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card : ℝ) * (d : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin X.length →
        Fin K)).toOuterMeasure good).toReal := by
  dsimp only
  let : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 hK
  set p_unif := Cslib.Probability.PMF.uniformOfFintype (Fin X.length → Fin K)
  set S := subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
  set good : Set (Fin X.length → Fin K) := {f |
    S = (∑ k : Fin K, subsetSumsUpTo d
      (partitionPart X f k : Multiset (Fin d → ℕ)) (smallTarget K t)) ∩ box d t}
  -- For each `z ∈ S`, fix a witnessing index set `I_z`
  have hrep : ∀ z ∈ S, ∃ I : Finset (Fin X.length), z = ∑ j ∈ I, X[j.val]'j.isLt := by
    intro z hz
    exact (mem_subsetSums_list_iff X z).1 (mem_subsetSumsUpTo_iff.1 hz).1
  classical
  choose witness h using fun (z : S) ↦ hrep z.1 z.2
  let badAt : S → Fin K → Fin d → Set (Fin X.length → Fin K) := fun z k ℓ ↦
    {f | smallTarget K t < ∑ j ∈ (witness z).filter (fun j ↦ f j = k), (X[j.val]'j.isLt) ℓ}
  let badUnion : Set (Fin X.length → Fin K) :=
    ⋃ z : S, ⋃ k : Fin K, ⋃ ℓ : Fin d, badAt z k ℓ
  have hcompl_sub : goodᶜ ⊆ badUnion := by
    intro f hf
    by_contra hnot
    apply hf
    refine Finset.Subset.antisymm ?_ (sum_subsetSumsUpTo_partitionPart_subset X f _ t)
    intro z hz
    have hzbox : z ∈ box d t := mem_box_iff.2 (mem_subsetSumsUpTo_iff.1 hz).2
    refine Finset.mem_inter.2 ⟨?_, hzbox⟩
    let zS : S := ⟨z, hz⟩
    have hz_eq : z = ∑ k : Fin K, ∑ j ∈ (witness zS).filter (fun j ↦ f j = k),
        X[j.val]'j.isLt := by
      change (zS : Fin d → ℕ) = _
      rw [h zS]
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    rw [hz_eq]
    refine sum_mem_finset_sum fun k _ ↦ ?_
    refine mem_subsetSumsUpTo_iff.2 ⟨mem_partitionPart_subsetSums X f k (witness zS), fun ℓ ↦ ?_⟩
    have hnot_at : f ∉ badAt zS k ℓ := fun hmem ↦
      hnot (Set.mem_iUnion.2 ⟨zS, Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨ℓ, hmem⟩⟩⟩)
    simp only [badAt, Set.mem_ofPred_eq, not_lt] at hnot_at
    simpa only [Finset.sum_apply] using hnot_at
  have hbad_le : (p_unif.toOuterMeasure goodᶜ).toReal ≤
      Real.exp (-(K : ℝ)) * (S.card : ℝ) * (d : ℝ) := by
    have hUnion_le : ∀ {ι : Type} [Fintype ι] (E : ι → Set (Fin X.length → Fin K)),
        p_unif.toOuterMeasure (⋃ i, E i) ≤ ∑ i, p_unif.toOuterMeasure (E i) := by
      intro ι _ E
      have h1 : p_unif.toOuterMeasure (⋃ i, E i) ≤ ∑' i, p_unif.toOuterMeasure (E i) :=
        MeasureTheory.measure_iUnion_le E
      rwa [tsum_fintype] at h1
    have hmono : p_unif.toOuterMeasure goodᶜ ≤
        ∑ z : S, ∑ k : Fin K, ∑ ℓ : Fin d, p_unif.toOuterMeasure (badAt z k ℓ) := by
      refine (p_unif.toOuterMeasure.mono hcompl_sub).trans ?_
      refine (hUnion_le (fun z : S ↦ ⋃ k : Fin K, ⋃ ℓ : Fin d, badAt z k ℓ)).trans ?_
      refine Finset.sum_le_sum fun z _ ↦ ?_
      refine (hUnion_le (fun k : Fin K ↦ ⋃ ℓ : Fin d, badAt z k ℓ)).trans ?_
      exact Finset.sum_le_sum fun k _ ↦ hUnion_le (fun ℓ : Fin d ↦ badAt z k ℓ)
    have hne_top : ∀ z : S, ∀ k : Fin K, ∀ ℓ : Fin d,
        p_unif.toOuterMeasure (badAt z k ℓ) ≠ ⊤ := fun z k ℓ ↦
      ne_top_of_le_ne_top ENNReal.one_ne_top (by
        calc
          p_unif.toOuterMeasure (badAt z k ℓ) ≤ p_unif.toOuterMeasure Set.univ :=
            p_unif.toOuterMeasure.mono (Set.subset_univ _)
          _ = 1 := by
            rw [PMF.toOuterMeasure_apply_fintype]
            simp only [Set.indicator_univ]
            simpa only [tsum_fintype] using p_unif.tsum_coe)
    have hsum_ne_top : ∑ z : S, ∑ k : Fin K, ∑ ℓ : Fin d,
        p_unif.toOuterMeasure (badAt z k ℓ) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun z _ ↦ ENNReal.sum_ne_top.2 fun k _ ↦
        ENNReal.sum_ne_top.2 fun ℓ _ ↦ hne_top z k ℓ
    have htoReal : (p_unif.toOuterMeasure goodᶜ).toReal ≤
        ∑ z : S, ∑ k : Fin K, ∑ ℓ : Fin d, (p_unif.toOuterMeasure (badAt z k ℓ)).toReal := by
      have h1 := ENNReal.toReal_mono hsum_ne_top hmono
      rw [ENNReal.toReal_sum (fun z _ ↦ ENNReal.sum_ne_top.2 fun k _ ↦
        ENNReal.sum_ne_top.2 fun ℓ _ ↦ hne_top z k ℓ)] at h1
      refine h1.trans_eq (Finset.sum_congr rfl fun z _ ↦ ?_)
      rw [ENNReal.toReal_sum (fun k _ ↦ ENNReal.sum_ne_top.2 fun ℓ _ ↦ hne_top z k ℓ)]
      exact Finset.sum_congr rfl fun k _ ↦ ENNReal.toReal_sum fun ℓ _ ↦ hne_top z k ℓ
    have heach : ∀ z : S, ∀ k : Fin K, ∀ ℓ : Fin d,
        (p_unif.toOuterMeasure (badAt z k ℓ)).toReal ≤ Real.exp (-(2 * (K : ℝ))) := fun z k ℓ ↦ by
      have hbox : ∑ j ∈ witness z, X[j.val]'j.isLt ∈ box d t := by
        rw [← h z]; exact mem_box_iff.2 (mem_subsetSumsUpTo_iff.1 z.2).2
      exact smallItems_single_coord_tail hK X t hX hbox k ℓ
    have hbound1 : ∑ z : S, ∑ k : Fin K, ∑ ℓ : Fin d,
        (p_unif.toOuterMeasure (badAt z k ℓ)).toReal ≤
        (S.card : ℝ) * (K : ℝ) * (d : ℝ) * Real.exp (-(2 * (K : ℝ))) := by
      calc
        ∑ z : S, ∑ k : Fin K, ∑ ℓ : Fin d, (p_unif.toOuterMeasure (badAt z k ℓ)).toReal
          ≤ ∑ _z : S, ∑ _k : Fin K, ∑ _ℓ : Fin d, Real.exp (-(2 * (K : ℝ))) :=
            Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun k _ ↦
              Finset.sum_le_sum fun ℓ _ ↦ heach z k ℓ
        _ = (S.card : ℝ) * (K : ℝ) * (d : ℝ) * Real.exp (-(2 * (K : ℝ))) := by
            simp [Finset.card_univ]; ring
    have hKexp : (K : ℝ) * Real.exp (-(2 * (K : ℝ))) ≤ Real.exp (-(K : ℝ)) := by
      have h1 : (K : ℝ) ≤ Real.exp (K : ℝ) := by linarith [Real.add_one_le_exp (K : ℝ)]
      have h2 : (K : ℝ) * Real.exp (-(K : ℝ)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(K : ℝ))).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have hsplit : Real.exp (-(2 * (K : ℝ))) = Real.exp (-(K : ℝ)) * Real.exp (-(K : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans_eq (one_mul _)
    have hbound2 : (S.card : ℝ) * (K : ℝ) * (d : ℝ) * Real.exp (-(2 * (K : ℝ))) ≤
        Real.exp (-(K : ℝ)) * (S.card : ℝ) * (d : ℝ) := by
      calc
        (S.card : ℝ) * (K : ℝ) * (d : ℝ) * Real.exp (-(2 * (K : ℝ)))
          = (S.card : ℝ) * (d : ℝ) * ((K : ℝ) * Real.exp (-(2 * (K : ℝ)))) := by ring
        _ ≤ (S.card : ℝ) * (d : ℝ) * Real.exp (-(K : ℝ)) :=
            mul_le_mul_of_nonneg_left hKexp (by positivity)
        _ = Real.exp (-(K : ℝ)) * (S.card : ℝ) * (d : ℝ) := by ring
    exact htoReal.trans (hbound1.trans hbound2)
  have hsum1 : (p_unif.toOuterMeasure good).toReal + (p_unif.toOuterMeasure goodᶜ).toReal = 1 := by
    rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
    have hnt1 : ∀ a : Fin X.length → Fin K, good.indicator p_unif a ≠ ⊤ := fun a ↦ by
      by_cases ha : a ∈ good <;> simp [ha, p_unif.apply_ne_top]
    have hnt2 : ∀ a : Fin X.length → Fin K, goodᶜ.indicator p_unif a ≠ ⊤ := fun a ↦ by
      by_cases ha : a ∈ goodᶜ <;> simp [ha, p_unif.apply_ne_top]
    rw [ENNReal.toReal_sum (fun a _ ↦ hnt1 a), ENNReal.toReal_sum (fun a _ ↦ hnt2 a),
      ← Finset.sum_add_distrib]
    have hpt : ∀ a : Fin X.length → Fin K,
        (good.indicator p_unif a).toReal + (goodᶜ.indicator p_unif a).toReal =
          (p_unif a).toReal := fun a ↦ by
      by_cases ha : a ∈ good <;> simp [ha]
    simp_rw [hpt]
    have htsum : ∑ a : Fin X.length → Fin K, p_unif a = 1 := by
      simpa only [tsum_fintype] using p_unif.tsum_coe
    have hto := congrArg ENNReal.toReal htsum
    rw [ENNReal.toReal_sum (fun a _ ↦ p_unif.apply_ne_top a), ENNReal.toReal_one] at hto
    exact hto
  linarith

/-- Existential corollary of Lemma 4.3 (for Claim `thm:unbounded-high-dim:clm:small-items`,
`main.tex:755-762`): if `exp(-K) * |S(X, t)| * d < 1`, there exists a `K`-partition of `X` whose
`smallTarget K t`-bounded subset sums recover `S(X, t)` after clipping to `box d t`. -/
theorem exists_smallItems_partition {d K : ℕ} (hK : 1 ≤ K)
    (X : List (Fin d → ℕ)) (t : ℕ)
    (hX : ∀ x ∈ X, x ∈ box d (t / K ^ 5))
    (hprob : Real.exp (-(K : ℝ)) *
      ((subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t).card : ℝ) * (d : ℝ) < 1) :
    ∃ f : Fin X.length → Fin K,
      subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t =
        (∑ k : Fin K, subsetSumsUpTo d
          (partitionPart X f k : Multiset (Fin d → ℕ)) (smallTarget K t)) ∩ box d t := by
  let : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 hK
  have hpos : 0 < ((Cslib.Probability.PMF.uniformOfFintype (Fin X.length → Fin K)).toOuterMeasure
      {f | subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t =
        (∑ k : Fin K, subsetSumsUpTo d
          (partitionPart X f k : Multiset (Fin d → ℕ)) (smallTarget K t)) ∩ box d t}).toReal :=
    lt_of_lt_of_le (sub_pos.2 hprob) (smallItems_highDim_prob hK X t hX)
  by_contra hnone
  push Not at hnone
  have hemp : {f : Fin X.length → Fin K |
      subsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t =
        (∑ k : Fin K, subsetSumsUpTo d
          (partitionPart X f k : Multiset (Fin d → ℕ)) (smallTarget K t)) ∩ box d t} = ∅ := by
    ext f; simpa using hnone f
  rw [hemp] at hpos
  simp only [PMF.toOuterMeasure_apply, Set.indicator_empty, tsum_zero, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Lemma 3.2 (`lem:small-items`, `main.tex:406-411`)**:
One-dimensional specialization of Lemma 4.3 (`d = 1`): for `K ≥ 1` and `X ⊆ [0 .. t / K^5]`, a
uniformly random `K`-partition recovers `S(X, t)` from `smallTarget K t`-bounded part subset sums
with probability at least `1 - exp(-K) * |S(X, t)|`. -/
theorem smallItems_1d_prob {K : ℕ} (hK : 1 ≤ K)
    (X : List ℕ) (t : ℕ) (hX : ∀ x ∈ X, x ≤ t / K ^ 5) :
    let _ : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 hK
    let good : Set (Fin X.length → Fin K) := {f |
      subsetSumsUpTo1D (X : Multiset ℕ) t =
        (∑ k : Fin K, subsetSumsUpTo1D
          (partitionPart X f k : Multiset ℕ) (smallTarget K t)) ∩ Finset.range (t + 1)}
    1 - Real.exp (-(K : ℝ)) * ((subsetSumsUpTo1D (X : Multiset ℕ) t).card : ℝ) ≤
      ((Cslib.Probability.PMF.uniformOfFintype
        (Fin X.length → Fin K)).toOuterMeasure good).toReal := by
  let : Nonempty (Fin K) := Fin.pos_iff_nonempty.1 hK
  set X1 : List (Fin 1 → ℕ) := X.map vec1Equiv.symm
  have hX1 : ∀ v ∈ X1, v ∈ box 1 (t / K ^ 5) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    exact mem_box_iff.2 fun i ↦ by
      have : i = 0 := Subsingleton.elim i 0; subst this; exact hX x hx
  have hbase := smallItems_highDim_prob hK X1 t hX1
  have hlen : X1.length = X.length := List.length_map _
  have hS1_eq : (subsetSumsUpTo 1 (X1 : Multiset (Fin 1 → ℕ)) t).image vec1Equiv =
      subsetSumsUpTo1D (X : Multiset ℕ) t := by
    have hcoe : (X1 : Multiset (Fin 1 → ℕ)) = (X : Multiset ℕ).map vec1Equiv.symm := by simp [X1]
    rw [hcoe]
    exact subsetSumsUpTo_one_equiv (X : Multiset ℕ) t
  have hcard : (subsetSumsUpTo 1 (X1 : Multiset (Fin 1 → ℕ)) t).card =
      (subsetSumsUpTo1D (X : Multiset ℕ) t).card := by
    rw [← hS1_eq]
    exact (Finset.card_image_of_injective _ vec1Equiv.injective).symm
  let e : (Fin X1.length → Fin K) ≃ (Fin X.length → Fin K) :=
    Equiv.arrowCongr (Fin.castOrderIso hlen).toEquiv (Equiv.refl (Fin K))
  have hgood_eq : ∀ f : Fin X1.length → Fin K,
      (subsetSumsUpTo 1 (X1 : Multiset (Fin 1 → ℕ)) t =
        (∑ k : Fin K, subsetSumsUpTo 1
          (partitionPart X1 f k : Multiset (Fin 1 → ℕ)) (smallTarget K t)) ∩ box 1 t) ↔
      (subsetSumsUpTo1D (X : Multiset ℕ) t =
        (∑ k : Fin K, subsetSumsUpTo1D
          (partitionPart X (e f) k : Multiset ℕ) (smallTarget K t)) ∩ Finset.range (t + 1)) := by
    intro f
    have hpart_eq : ∀ k : Fin K,
        (partitionPart X1 f k : Multiset (Fin 1 → ℕ)) =
          (partitionPart X (e f) k : Multiset ℕ).map vec1Equiv.symm := by
      intro k
      have hl : partitionPart X1 f k = (partitionPart X (e f) k).map vec1Equiv.symm := by
        unfold partitionPart
        have hfin : List.finRange X1.length =
            (List.finRange X.length).map (Fin.cast hlen.symm) := by
          refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
            apply Fin.ext; simp
        rw [hfin, List.filterMap_map, List.map_filterMap]
        refine List.filterMap_congr fun j _ ↦ ?_
        have heval : f (Fin.cast hlen.symm j) = e f j := by
          simp [e, Equiv.arrowCongr]
        dsimp only [Function.comp_apply]
        rw [heval]
        split_ifs
        · simp [X1]
        · rfl
      rw [hl]; simp
    have hbox_img : ∀ A : Finset (Fin 1 → ℕ),
        (A ∩ box 1 t).image vec1Equiv = A.image vec1Equiv ∩ Finset.range (t + 1) := by
      intro A
      ext y
      simp only [Finset.mem_image, Finset.mem_inter, Finset.mem_range, Nat.lt_succ_iff, mem_box_iff]
      constructor
      · rintro ⟨v, ⟨hvA, hvbox⟩, rfl⟩
        exact ⟨⟨v, hvA, rfl⟩, by simpa using hvbox 0⟩
      · rintro ⟨⟨v, hvA, rfl⟩, hle⟩
        refine ⟨v, ⟨hvA, fun i ↦ ?_⟩, rfl⟩
        have : i = 0 := Subsingleton.elim i 0
        subst this; exact hle
    have hsum_img : ((∑ k : Fin K, subsetSumsUpTo 1
          (partitionPart X1 f k : Multiset (Fin 1 → ℕ)) (smallTarget K t)) ∩ box 1 t).image
          vec1Equiv =
        (∑ k : Fin K, subsetSumsUpTo1D
          (partitionPart X (e f) k : Multiset ℕ) (smallTarget K t)) ∩ Finset.range (t + 1) := by
      rw [hbox_img]
      congr 1
      have himg_add : ∀ A B : Finset (Fin 1 → ℕ),
          (A + B).image vec1Equiv = A.image vec1Equiv + B.image vec1Equiv := fun A B ↦ by
        ext y
        simp only [Finset.mem_image, Finset.mem_add]
        constructor
        · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
          exact ⟨vec1Equiv a, ⟨a, ha, rfl⟩, vec1Equiv b, ⟨b, hb, rfl⟩, (map_add vec1Equiv a b).symm⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
          exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, map_add vec1Equiv a b⟩
      have hmap_sum : ∀ s : Finset (Fin K),
          (∑ k ∈ s, subsetSumsUpTo 1 (partitionPart X1 f k : Multiset (Fin 1 → ℕ))
              (smallTarget K t)).image vec1Equiv =
          ∑ k ∈ s, (subsetSumsUpTo 1 (partitionPart X1 f k : Multiset (Fin 1 → ℕ))
              (smallTarget K t)).image vec1Equiv := by
        intro s
        induction s using Finset.induction with
        | empty =>
          ext y
          simp only [Finset.sum_empty, Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hx0 : x = 0 := Finset.mem_singleton.1 hx
            subst hx0
            exact Finset.mem_singleton.2 (map_zero vec1Equiv)
          · intro hy
            have hy0 : y = 0 := Finset.mem_singleton.1 hy
            subst hy0
            exact ⟨0, Finset.mem_singleton_self 0, map_zero vec1Equiv⟩
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, himg_add, ih]
      rw [hmap_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hpart_eq k, subsetSumsUpTo_one_equiv]
    constructor
    · intro heq
      rw [← hS1_eq, ← hsum_img, heq]
    · intro heq
      have himg : (subsetSumsUpTo 1 (X1 : Multiset (Fin 1 → ℕ)) t).image vec1Equiv =
          ((∑ k : Fin K, subsetSumsUpTo 1
            (partitionPart X1 f k : Multiset (Fin 1 → ℕ)) (smallTarget K t)) ∩ box 1 t).image
            vec1Equiv := by rw [hS1_eq, hsum_img, heq]
      exact Finset.image_injective vec1Equiv.injective himg
  have hmeas_eq :
      (Cslib.Probability.PMF.uniformOfFintype (Fin X1.length → Fin K)).toOuterMeasure
        {f | subsetSumsUpTo 1 (X1 : Multiset (Fin 1 → ℕ)) t =
          (∑ k : Fin K, subsetSumsUpTo 1
            (partitionPart X1 f k : Multiset (Fin 1 → ℕ)) (smallTarget K t)) ∩ box 1 t} =
      (Cslib.Probability.PMF.uniformOfFintype (Fin X.length → Fin K)).toOuterMeasure
        {f | subsetSumsUpTo1D (X : Multiset ℕ) t =
          (∑ k : Fin K, subsetSumsUpTo1D
            (partitionPart X f k : Multiset ℕ) (smallTarget K t)) ∩ Finset.range (t + 1)} := by
    rw [PMF.toOuterMeasure_apply_fintype, PMF.toOuterMeasure_apply_fintype]
    refine Fintype.sum_equiv e _ _ fun f ↦ ?_
    simp only [Set.indicator, Set.mem_ofPred_eq, Cslib.Probability.PMF.uniformOfFintype_apply,
      Fintype.card_pi, Fintype.card_fin, hlen]
    by_cases hf : subsetSumsUpTo 1 (X1 : Multiset (Fin 1 → ℕ)) t =
        (∑ k : Fin K, subsetSumsUpTo 1
          (partitionPart X1 f k : Multiset (Fin 1 → ℕ)) (smallTarget K t)) ∩ box 1 t
    · simp only [hf, (hgood_eq f).1 hf, ↓reduceIte]
    · have hf' : ¬(subsetSumsUpTo1D (X : Multiset ℕ) t =
          (∑ k : Fin K, subsetSumsUpTo1D
            (partitionPart X (e f) k : Multiset ℕ) (smallTarget K t)) ∩ Finset.range (t + 1)) :=
        fun h ↦ hf ((hgood_eq f).2 h)
      simp only [hf, hf', ↓reduceIte]
  dsimp only at hbase ⊢
  rw [hcard, hmeas_eq, Nat.cast_one, mul_one] at hbase
  exact hbase

end Papers.arxiv_2410_21942
